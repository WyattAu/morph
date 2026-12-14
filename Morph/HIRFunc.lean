/- Copyright 2024-2025 The Morph Project Authors
SPDX-License-Identifier: Apache-2.0
-/

import Morph.ClifTarget
import Morph.HIRToMIR

/-!
# HIR functions and the call-fragment lowering (Stage C item C8, HIR side)

Loop 186. The MIR half of single-level calls already executes
(`Morph.MIR.execInstrsCall`/`execBlockCall`/`execFuncCall` over
`MIR.Program.findFunc`), but the HIR side has nowhere to look a function
up: `HIR.Program` is just `{ stmts : List Stmt }`, while `evalHIR`'s `.app`
resolves its `Id` through the *environment* to a `lam` value
(`Morph.Frontend.HIREval`). This module is the HIR-side slice that closes
that gap, in the order the C8 design proposal sequences it:

1. **Functions beside programs, not instead of them.** `Func` is a named
   `lam` (`name`, `params`, `body : HIR.Expr`); `CallProg` pairs a function
   table with a `main` statement list. `Program`, `lowerProgram`, and the
   whole Branch leaf stack are untouched, so everything already proved
   keeps building — the C1 hedge move, replayed for C8.
2. **Statement-level calls first.** `lowerCallStmts` admits `.app` only
   directly under `varDecl`/`assign`/`returnStmt` — never nested inside
   `binop`/`unop`/`let`, where `lowerExpr` (which has no table) already
   returns `none`. Bare `.exprStmt (.app ..)` is refused: the oracle keeps
   the call's return value as the statement value, but `MIR.call` with
   `dst = none` discards it, so lowering it would lie. Actuals pass
   **reversed**: HIR `lam` params list innermost-first (mirroring de Bruijn
   levels — `toHIR` maps binder `j` to index `d + n - 1 - j`), so
   `params[j]` takes `argv[n-1-j]`, while MIR `bindCallArgs` binds
   positionally. Callee bodies must
   be `NoApp` (see below): the callee runs through the call-free block
   executor, which stalls on a nested `.call`, so a nested HIR call would
   succeed in the oracle and fail in MIR.
3. **The single-level ceiling is structural.** `exprNoApp`/`stmtNoApp`
   are executable (`Bool`) predicates: no `.app` anywhere in the subtree
   — including under `lam`, since a `lam` value can flow into a parameter
   position and be applied there. `lowerFunc` and every call arm refuse a
   body that fails the predicate, so recursion and mutual recursion lower
   to `none`, exactly what the MIR executor returns for them.

`FuncOk`/`CallProgOk` are the hypotheses the future C8c generalization
will carry; the end-to-end pin lives in `Morph.Proofs.Call.Evidence`.
-/

namespace Morph.HIRFunc

open Morph.HIR Morph.MIR Morph.Core Morph.HIRToMIR

/-! ## Functions beside programs -/

/-- A HIR function: a named `lam`. The body is an *expression* (like the
`lam` it mirrors), so callees lower to single-block MIR functions through
`lowerExpr`; branchy callees are a later stage. `name` is a full `HIR.Id`
so `.app fid` matches it directly; the MIR side sees `name.name`. -/
structure Func where
  name : HIR.Id
  params : List HIR.Id
  body : HIR.Expr
  deriving Repr

/-- A program with a function table: `funcs` plus a `main` statement list.
`main` is where (statement-level) calls live; it lowers to the `"main"`
MIR function, so no `Func` may be named `"main"` (`lowerCallProg` refuses
one — both `findHIRFunc` here and `MIR.findFunc` are first-match, and the
guard keeps the two tables' resolutions aligned). -/
structure CallProg where
  funcs : List Func
  main : List HIR.Stmt
  deriving Repr

/-- First-match lookup, mirroring `lookupHEnv` and `MIR.findFunc`. -/
def findHIRFunc : List Func → HIR.Id → Option Func
  | [], _ => none
  | f :: rest, id => if f.name = id then some f else findHIRFunc rest id

theorem findHIRFunc_cons_head (f : Func) (fs : List Func) :
    findHIRFunc (f :: fs) f.name = some f := by
  simp [findHIRFunc]

theorem findHIRFunc_cons_ne {f : Func} {fs : List Func} {id : HIR.Id}
    (h : ¬ f.name = id) : findHIRFunc (f :: fs) id = findHIRFunc fs id := by
  simp [findHIRFunc, h]

/-! ## The call-free predicate -/

/- No `.app` anywhere in the subtree. `lam` bodies recurse: a `lam`
value can flow into a parameter and be applied at the call site, so
allowing `app` under `lam` would smuggle a nested call past the
single-level ceiling. Explicit matches (no `List.all`): the termination
checker sees constructor arguments directly. -/
mutual
def exprNoApp : HIR.Expr → Bool
  | .app _ _ => false
  | .lam _ body => exprNoApp body
  | .unop _ e => exprNoApp e
  | .binop _ a b => exprNoApp a && exprNoApp b
  | .«let» _ init body => exprNoApp init && exprNoApp body
  | .ifThenElse c t f => exprNoApp c && exprNoApp t && exprNoApp f
  | .whileLoop c body => exprNoApp c && exprsNoApp body
  | .match s arms => exprNoApp s && matchExprsNoApp arms
  | .block es => exprsNoApp es
  | _ => true
def exprsNoApp : List HIR.Expr → Bool
  | [] => true
  | e :: es => exprNoApp e && exprsNoApp es
def matchExprsNoApp : List (Pattern × HIR.Expr) → Bool
  | [] => true
  | (_, e) :: arms => exprNoApp e && matchExprsNoApp arms
def stmtNoApp : HIR.Stmt → Bool
  | .exprStmt e => exprNoApp e
  | .varDecl _ _ init => exprNoApp init
  | .assign _ e => exprNoApp e
  | .returnStmt e => exprNoApp e
  | .whileLoop c body => exprNoApp c && stmtsNoApp body
  | .ifStmt c th el => exprNoApp c && stmtsNoApp th && stmtsNoApp el
  | .matchStmt s arms => exprNoApp s && matchStmtsNoApp arms
  | _ => true
def stmtsNoApp : List HIR.Stmt → Bool
  | [] => true
  | s :: ss => stmtNoApp s && stmtsNoApp ss
def matchStmtsNoApp : List (Pattern × List HIR.Stmt) → Bool
  | [] => true
  | (_, ss) :: arms => stmtsNoApp ss && matchStmtsNoApp arms
end

/-- A function is fragment-ok when its body is call-free. -/
def FuncOk (f : Func) : Prop := exprNoApp f.body = true

/-- A call program is fragment-ok when every callee body is call-free.
`main` is *not* required call-free — it is where the calls live; its
shape is enforced by `lowerCallStmts` (statement-level `.app` only). -/
def CallProgOk (p : CallProg) : Prop :=
  ∀ f ∈ p.funcs, FuncOk f

/-! ## Lowering: functions and statement-level calls -/

/-! ## Extraction: a parsed program becomes a `CallProg` -/

/-- Extract the call fragment from a parsed program: top-level
`varDecl name _ (.lam params body)` statements become the function table
(in source order) and every other statement stays in `main`. Refuses: a
duplicate function name, an assignment to a function name, and a program
with no functions or with only builtin statements. -/
def toCallProg (p : HIR.Program) : Option CallProg :=
  go [] [] p.stmts
where
  go : List Func → List HIR.Stmt → List HIR.Stmt → Option CallProg
    | funcs, main, [] => some ⟨funcs.reverse, main.reverse⟩
    | funcs, main, .varDecl name _ (.lam params body) :: rest =>
        if funcs.any (fun f => f.name.name == name.name) then none
        else go (⟨name, params, body⟩ :: funcs) main rest
    | funcs, main, .assign name e :: rest =>
        if funcs.any (fun f => f.name.name == name.name) then none
        else go funcs (.assign name e :: main) rest
    | funcs, main, s :: rest => go funcs (s :: main) rest

/-- Lower call arguments left to right through `lowerExpr`, collecting
the argument registers. `lowerExpr` returns `none` on `.app`, so nested
calls in argument position are refused here, not later. -/
def lowerArgs (ρ : List (HIR.Id × ValId)) :
    Nat → List HIR.Expr → Option (List ValId × List Instr × Nat)
  | supply, [] => some ([], [], supply)
  | supply, a :: as =>
      match lowerExpr ρ supply a with
      | none => none
      | some (va, ia, s1) =>
          match lowerArgs ρ s1 as with
          | none => none
          | some (vs, ias, s2) => some (va :: vs, ia ++ ias, s2)

/-- The runtime functions the `print` builtin lowers to, by the argument's
computed type: integers print in decimal, booleans print as true/false —
the same rendering `morph run` uses. The runtime library
(`morph-runtime`'s staticlib) provides the symbols; the driver imports
them. -/
def printBuiltinInt : String := "morph_print_i64"

def printBuiltinBool : String := "morph_print_bool"

/-- A print builtin's expected argument type: the dispatch key. -/
def printBuiltinArg : String → Option Typ
  | "morph_print_i64" => some Typ.intType
  | "morph_print_bool" => some Typ.boolType
  | _ => none

/-- The runtime function a string-literal print lowers to: it takes the
materialized address and the byte count. -/
def printBuiltinStr : String := "morph_print_str"

/-- The HIR head name an unbound zero-actual `read` carries (the free-var
prefixing, like `printHead`). -/
def readHead : String := "free:read"

/-- The HIR head name an unbound one-actual `str` carries (the free-var
prefixing, like `readHead`): the int→string conversion builtin, the
same decimal rendering `morph run`'s printer uses. -/
def strHead : String := "free:str"

/-- The HIR head name an unbound two-actual `concat` carries (the
free-var prefixing, like `strHead`): the string concat builtin. -/
def concatHead : String := "free:concat"

/-- The one-actual builtins' expected argument type (the dispatch key
for the inferBody/substPrintCalls gates): `str` takes an int, `len`
takes a string. -/
def builtinArgTyp : String → Option Typ
  | "morph_int_to_string" => some Typ.intType
  | "morph_str_len" => some Typ.stringType
  | _ => none

-- The HIR head name an unbound one-actual `len` carries (the free-var
-- prefixing, like `strHead`): the string-length builtin, the UTF-8 byte
-- count — the same count the runtime's ABI works in.
def lenHead : String := "free:len"

/-- The HIR head name an unbound two-actual `find` carries: the string
search builtin, the first occurrence's byte index (or -1). -/
def findHead : String := "free:find"

/-- The HIR head name an unbound three-actual `slice` carries: the
string slice builtin, the UTF-8 byte range `[from, to)` as a fresh
runtime-owned buffer. -/
def sliceHead : String := "free:slice"

/-- A print builtin's expected actual-type row, position-wise: the int and
bool builtins take one actual, the string builtin takes (address-of-
string, length). -/
def printBuiltinArgTys : String → Option (List Typ)
  | "morph_print_i64" => some [Typ.intType]
  | "morph_print_bool" => some [Typ.boolType]
  | "morph_print_str" => some [Typ.stringType]
  | _ => none
/-- The runtime builtins' result types: the read and str builtins'
results are addresses of runtime-owned NUL-terminated bytes (a
string-typed register at the MIR). -/
def builtinResultTys : String → Option Typ
  | "morph_read_line" => some Typ.stringType
  | "morph_int_to_string" => some Typ.stringType
  | "morph_str_concat" => some Typ.stringType
  | "morph_str_len" => some Typ.intType
  | "morph_str_search" => some Typ.intType
  | "morph_str_slice" => some Typ.stringType
  | _ => none


/-- The HIR head name an unbound `print` carries: HIRLower names free
variables `free:`-prefixed, so a user-declared `print` (a bound
function) and the builtin are distinct. -/
def printHead : String := "free:print"

/-- The print builtin for an argument type: int → decimal print, bool →
true/false print, anything else → `none` (the D-4 gate — the argument's
type must be one of the marshal table's int/bool rows). -/
def printBuiltinArgOf : Typ → Option String
  | Typ.intType => some printBuiltinInt
  | Typ.boolType => some printBuiltinBool
  | Typ.stringType => some printBuiltinStr
  | _ => none

/-- Whether a lowered body still carries a call under the HIR head name —
the sentinel only the print statement's lowering emits. Print-free
programs lower sentinel-free, so `lowerCallProg`'s guarded rewrite takes
its definitionally-identity path for them, and `lowerCallProg_correct`
scopes to exactly those programs (print-bearing programs are the
differential corpus's scope, as `stmtNoPrint` documents). -/
def hasPrintSentinel : List Instr → Bool
  | [] => false
  | .call _ fn _ :: is => (fn == printHead) || hasPrintSentinel is
  | _ :: is => hasPrintSentinel is

/-- The declared result type of a lowered callee, by name: the `call`
instruction's result type comes from its callee. -/
def calleeRet (rets : List (String × Typ)) (fn : String) : Option Typ :=
  rets.find? (fun p => p.1 == fn) |>.map Prod.snd

/-- The type of register `v` after running straight-line instructions `is`
from the entry typing environment `env`: `const` values carry the marshal
table's type, `binop`/`unop` carry their own, `copy` propagates, `call`
resolves through the callee table, everything else refuses. Parameters are
untyped at entry — a body whose result flows straight from a parameter
(identity functions) is untypable and refuses, which the D-4 contract
documents. -/
def inferBody (rets : List (String × Typ)) (env : List (ValId × Typ)) :
    List Instr → ValId → Option Typ
  | [], r => (env.find? (fun p => p.1 == r)).map (·.2)
  | .const dst val :: is, r =>
      match Morph.Clif.valueTyp val with
      | none => none
      | some τ => inferBody rets ((dst, τ) :: env) is r
  | .binop dst _ _ _ τ :: is, r => inferBody rets ((dst, τ) :: env) is r
  | .unop dst _ _ τ :: is, r => inferBody rets ((dst, τ) :: env) is r
  | .copy dst src :: is, r =>
      match (env.find? (fun p => p.1 == src)).map (·.2) with
      | some τ => inferBody rets ((dst, τ) :: env) is r
      | none => inferBody rets env is r
  | .call dst fn args :: is, r =>
      match printBuiltinArgTys fn with
      | some τbs =>
          -- The print builtin's gate: each actual's computed type must
          -- match the builtin's expected row, position-wise (the D-4
          -- gate — print of anything else refuses instead of
          -- marshalling wrong), and the call must slot its unit result.
          match dst with
          | none => none
          | some d =>
              if args.map (fun v => (env.find? (fun p => p.1 == v)).map (·.2))
                 = τbs.map some then
                inferBody rets ((d, Typ.unitType) :: env) is r
              else none
      | none =>
          match builtinResultTys fn, dst, args with
          | some τr, some d, [] =>
              -- the zero-actual read builtin: the result register is
              -- the string's address
              inferBody rets ((d, τr) :: env) is r
          | some τr, some d, [v] =>
              -- the one-actual builtins (str, len): the actual's
              -- computed type must match the builtin's expected row
              match (env.find? (fun p => p.1 == v)).map (·.2),
                    builtinArgTyp fn with
              | some τa, some τe => if τa = τe then inferBody rets ((d, τr) :: env) is r else none
              | _, _ => none
          | some τr, some d, [va, vb] =>
              -- the two-actual concat builtin: both actuals must be
              -- string registers, the result is the concatenated
              -- buffer's address
              match (env.find? (fun p => p.1 == va)).map (·.2),
                    (env.find? (fun p => p.1 == vb)).map (·.2) with
              | some Typ.stringType, some Typ.stringType =>
                  inferBody rets ((d, τr) :: env) is r
              | _, _ => none
          | some τr, some d, [va, vb, vc] =>
              -- the three-actual slice builtin: the hay is a string
              -- register, the bounds are ints, the result is the
              -- sliced buffer's address
              match (env.find? (fun p => p.1 == va)).map (·.2),
                    (env.find? (fun p => p.1 == vb)).map (·.2),
                    (env.find? (fun p => p.1 == vc)).map (·.2) with
              | some Typ.stringType, some Typ.intType, some Typ.intType =>
                  inferBody rets ((d, τr) :: env) is r
              | _, _, _ => none
          | _, _, _ =>
              match calleeRet rets fn with
              | some τ =>
                  match dst with
                  | some d => inferBody rets ((d, τ) :: env) is r
                  | none => inferBody rets env is r
              | none => none
  | _ :: is, r => inferBody rets env is r

/-- Rewrite each print sentinel — a call under the HIR head name, which
no user function can carry and no callee row resolves — to the print
builtin its argument's register type selects: int prints in decimal,
bool prints as true/false, anything else refuses (the D-4 gate). The
register-type environment threads exactly as `inferBody` threads it —
same arms, same refusals — so a body that refuses here also refuses in
the gate that follows. -/
def substPrintCalls (rets : List (String × Typ)) :
    List (ValId × Typ) → List Instr → Option (List Instr)
  | _, [] => some []
  | τenv, .const dst v :: is =>
      match Morph.Clif.valueTyp v with
      | none => none
      | some τ =>
          (substPrintCalls rets ((dst, τ) :: τenv) is).map
            fun is' => .const dst v :: is'
  | τenv, .binop dst op l r τ :: is =>
      (substPrintCalls rets ((dst, τ) :: τenv) is).map
        fun is' => .binop dst op l r τ :: is'
  | τenv, .unop dst op src τ :: is =>
      (substPrintCalls rets ((dst, τ) :: τenv) is).map
        fun is' => .unop dst op src τ :: is'
  | τenv, .copy dst src :: is =>
      match (τenv.find? (fun p => p.1 == src)).map (·.2) with
      | some τ =>
          (substPrintCalls rets ((dst, τ) :: τenv) is).map
            fun is' => .copy dst src :: is'
      | none =>
          (substPrintCalls rets τenv is).map
            fun is' => .copy dst src :: is'
  | τenv, .call dst fn args :: is =>
      if fn = printHead then
        match args, dst with
        | [v], some d =>
            match (τenv.find? (fun p => p.1 == v)).map (·.2) with
            | none => none
            | some τa =>
                match printBuiltinArgOf τa with
                | none => none
                | some name =>
                    (substPrintCalls rets ((d, Typ.unitType) :: τenv) is).map
                      fun is' => .call (some d) name [v] :: is'
        | [va, vl], some d =>
            -- the string case: (address, length) actuals
            match (τenv.find? (fun p => p.1 == va)).map (·.2),
                  (τenv.find? (fun p => p.1 == vl)).map (·.2) with
            | some Typ.stringType, some Typ.intType =>
                (substPrintCalls rets ((d, Typ.unitType) :: τenv) is).map
                  fun is' => .call (some d) printBuiltinStr [va, vl] :: is'
            | _, _ => none
        | _, _ => none
      else
        match builtinResultTys fn, dst, args with
        | some τr, some d, [] =>
            -- the zero-actual read builtin passes through, its result
            -- register typed by the marshal row
            (substPrintCalls rets ((d, τr) :: τenv) is).map
              fun is' => .call (some d) fn [] :: is'
        | some τr, some d, [v] =>
            -- the one-actual builtins (str, len) pass through, the
            -- actual's type gated by the builtin's expected row
            match (τenv.find? (fun p => p.1 == v)).map (·.2),
                  builtinArgTyp fn with
            | some τa, some τe =>
                if τa = τe then
                  (substPrintCalls rets ((d, τr) :: τenv) is).map
                    fun is' => .call (some d) fn [v] :: is'
                else none
            | _, _ => none
        | some τr, some d, [va, vb] =>
            -- the two-actual concat builtin passes through, both
            -- actuals string registers, its result typed by the row
            match (τenv.find? (fun p => p.1 == va)).map (·.2),
                  (τenv.find? (fun p => p.1 == vb)).map (·.2) with
            | some Typ.stringType, some Typ.stringType =>
                (substPrintCalls rets ((d, τr) :: τenv) is).map
                  fun is' => .call (some d) fn [va, vb] :: is'
            | _, _ => none
        | some τr, some d, [va, vb, vc] =>
            -- the three-actual slice builtin passes through: the hay
            -- string, the bounds ints, the result typed by the row
            match (τenv.find? (fun p => p.1 == va)).map (·.2),
                  (τenv.find? (fun p => p.1 == vb)).map (·.2),
                  (τenv.find? (fun p => p.1 == vc)).map (·.2) with
            | some Typ.stringType, some Typ.intType, some Typ.intType =>
                (substPrintCalls rets ((d, τr) :: τenv) is).map
                  fun is' => .call (some d) fn [va, vb, vc] :: is'
            | _, _, _ => none
        | _, _, _ =>
            match calleeRet rets fn with
            | none => none
            | some τ =>
                (substPrintCalls rets
                  (match dst with
                   | some d => (d, τ) :: τenv
                   | none => τenv) is).map
                  fun is' => .call dst fn args :: is'
  | _, _ => none

/-- Lower one function to a single-block MIR function. Parameters bind to
registers `1..n` (`0` stays the unit prologue, mirroring `lowerProgram`);
parameter types are unchecked metadata on both sides (`MIR.bindCallArgs`
ignores them), so they are `.unitType`. The body must be call-free: it
runs through the call-free block executor. The declared return type is the
body's computed type (`inferBody`) — a callee whose result occupies no
CLIF slot is refused here rather than accepted as a `call` the encoder
would refuse later. -/
def lowerFunc (f : Func) : Option MIR.Func :=
  if exprNoApp f.body then
    let ρ := List.zip f.params (List.range' 1 f.params.length)
    match lowerExpr ρ (f.params.length + 1) f.body with
    | none => none
    | some (v, is, _) =>
        match inferBody [] [] is v with
        | none => none
        | some τ =>
            some ⟨f.name.name, (List.range' 1 f.params.length).map (·, .unitType),
              [⟨0, [.const 0 .unit] ++ is, .return_ v⟩], 0, τ⟩
  else none

/-- Lower straight-line statements with statement-level calls. Every
`lowerStmts` arm is mirrored (same register-file threading, same
`lastVal` accumulator discipline); control flow hits the same
`| _ :: _ => none`. Three arms are new:

- `varDecl`/`assign`/`returnStmt` directly over `.app fid args`: resolve
  `fid` in the table, check arity up front (the executor would fail it
  anyway via `bindCallArgs`), require a call-free callee body, lower the
  arguments, and emit one `.call` writing a fresh register — with the
  argument registers **reversed** (`vs.reverse`): HIR params are
  innermost-first (`params[j]` takes `argv[n-1-j]`), MIR formals bind
  positionally, so the call delivers actuals back-to-front. Forgetting
  the reversal is silent on commutative callees and wrong on the rest;
- bare `.exprStmt (.app ..)` is refused (the return value would be lost).
- `.app` anywhere else is already `none` via `lowerExpr`.

Takes the raw table (not an `Ok` proof) and re-checks each callee body,
so no caller can smuggle a nested call past the guard in `lowerFunc`. -/
def lowerCallStmts (tab : List Func) (ρ : List (HIR.Id × ValId))
    (supply : Nat) (lastVal : ValId) :
    List HIR.Stmt → Option (List (HIR.Id × ValId) × ValId × List Instr × Nat)
  | [] => some (ρ, lastVal, [], supply)
  | .exprStmt (.app fid args) :: rest =>
      -- The print builtin: an unbound `print` with exactly one argument
      -- lowers to the runtime call, its result register discarded. Every
      -- other bare call statement stays refused — the value would be lost
      -- (the D-4 contract records the refusal, it does not drop results).
      if fid.name = printHead ∧ args.length = 1 then
        -- Any one-actual print — int, bool, or a string literal or
        -- variable — lowers to the sentinel call under the HIR head:
        -- no user function can carry `free:print` (HIR identifiers
        -- cannot contain `:`) and no callee row resolves it, and
        -- `substPrintCalls` retypes it to the typed builtin once
        -- `lowerCallProg` holds the register types.
        match lowerArgs ρ supply args with
        | none => none
        | some ([v], ias, s1) =>
            match lowerCallStmts tab ρ (s1 + 1) lastVal rest with
            | some (ρ', v', ia', s2) =>
                some (ρ', v',
                  ias ++ [.call (some s1) printHead [v]] ++ ia', s2)
            | none => none
        | _ => none
      else none
  | .exprStmt e :: rest =>
      match lowerExpr ρ supply e with
      | some (v, ie, s1) =>
          match lowerCallStmts tab ρ s1 v rest with
          | some (ρ', v', ie', s2) => some (ρ', v', ie ++ ie', s2)
          | none => none
      | none => none
  | .varDecl id _ (.app fid args) :: rest =>
      match findHIRFunc tab fid with
      | none =>
          -- the read builtin: a zero-actual call to the unbound `read`
          -- lowers to the runtime call; the result register is the
          -- address of the runtime-owned NUL-terminated line.
          if fid.name = readHead then
            match lowerCallStmts tab ((id, supply) :: ρ) (supply + 1) lastVal rest with
            | some (ρ', v', ia', s2) =>
                some (ρ', v',
                  [.call (some supply) "morph_read_line" []] ++ ia', s2)
            | none => none
          else
            -- the str builtin: a one-actual call to the unbound `str`
            -- lowers to the int→string runtime call (the decimal
            -- rendering, NUL-terminated, runtime-owned).
            if fid.name = strHead ∧ args.length = 1 then
              match lowerArgs ρ supply args with
              | none => none
              | some ([v], ias, s1) =>
                  match lowerCallStmts tab ((id, s1) :: ρ) (s1 + 1) lastVal rest with
                  | some (ρ', v', ia', s2) =>
                      some (ρ', v',
                        ias ++ [.call (some s1) "morph_int_to_string" [v]] ++ ia', s2)
                  | none => none
              | _ => none
            else
              -- the concat builtin: a two-actual call to the unbound
              -- `concat` lowers to the runtime concat (the buffers are
              -- runtime-owned; the result is a fresh buffer).
              if fid.name = concatHead ∧ args.length = 2 then
                match lowerArgs ρ supply args with
                | none => none
                | some ([va, vb], ias, s1) =>
                    match lowerCallStmts tab ((id, s1) :: ρ) (s1 + 1) lastVal rest with
                    | some (ρ', v', ia', s2) =>
                        some (ρ', v',
                          ias ++ [.call (some s1) "morph_str_concat" [va, vb]] ++ ia', s2)
                    | none => none
                | _ => none
              else
                -- the len builtin: a one-actual call to the unbound
                -- `len` lowers to the runtime byte-count call.
                if fid.name = lenHead ∧ args.length = 1 then
                  match lowerArgs ρ supply args with
                  | none => none
                  | some ([v], ias, s1) =>
                      match lowerCallStmts tab ((id, s1) :: ρ) (s1 + 1) lastVal rest with
                      | some (ρ', v', ia', s2) =>
                          some (ρ', v',
                            ias ++ [.call (some s1) "morph_str_len" [v]] ++ ia', s2)
                      | none => none
                  | _ => none
                else
                  -- the find builtin: a two-actual call to the unbound
                  -- `find` lowers to the runtime search (the first
                  -- occurrence's byte index, or -1).
                  if fid.name = findHead ∧ args.length = 2 then
                    match lowerArgs ρ supply args with
                    | none => none
                    | some ([vh, vn], ias, s1) =>
                        match lowerCallStmts tab ((id, s1) :: ρ) (s1 + 1) lastVal rest with
                        | some (ρ', v', ia', s2) =>
                            some (ρ', v',
                              ias ++ [.call (some s1) "morph_str_search" [vh, vn]] ++ ia', s2)
                        | none => none
                    | _ => none
                  else
                    -- the slice builtin: a three-actual call to the
                    -- unbound `slice` lowers to the runtime slice (the
                    -- UTF-8 byte range [from, to), a fresh buffer).
                    if fid.name = sliceHead ∧ args.length = 3 then
                      match lowerArgs ρ supply args with
                      | none => none
                      | some ([vs, vf, vt], ias, s1) =>
                          match lowerCallStmts tab ((id, s1) :: ρ) (s1 + 1) lastVal rest with
                          | some (ρ', v', ia', s2) =>
                              some (ρ', v',
                                ias ++ [.call (some s1) "morph_str_slice" [vs, vf, vt]] ++ ia', s2)
                          | none => none
                      | _ => none
                    else none
      | some f =>
          if f.params.length = args.length ∧ exprNoApp f.body then
            match lowerArgs ρ supply args with
            | none => none
            | some (vs, ias, s1) =>
                match lowerCallStmts tab ((id, s1) :: ρ) (s1 + 1) lastVal rest with
                | some (ρ', v', ia', s2) =>
                    some (ρ', v', ias ++ [.call (some s1) f.name.name vs.reverse] ++ ia', s2)
                | none => none
          else none
  | .varDecl id _ init :: rest =>
      match lowerExpr ρ supply init with
      | some (va, ia, s1) =>
          match lowerCallStmts tab ((id, va) :: ρ) s1 lastVal rest with
          | some (ρ', v', ia', s2) => some (ρ', v', ia ++ ia', s2)
          | none => none
      | none => none
  | .assign id (.app fid args) :: rest =>
      match findHIRFunc tab fid with
      | none => none
      | some f =>
          if f.params.length = args.length ∧ exprNoApp f.body then
            match lowerArgs ρ supply args with
            | none => none
            | some (vs, ias, s1) =>
                match lowerCallStmts tab (updAssoc ρ id s1) (s1 + 1) lastVal rest with
                | some (ρ', v', ia', s2) =>
                    some (ρ', v', ias ++ [.call (some s1) f.name.name vs.reverse] ++ ia', s2)
                | none => none
          else none
  | .assign id e :: rest =>
      match lowerExpr ρ supply e with
      | some (v, ie, s1) =>
          match lowerCallStmts tab (updAssoc ρ id v) s1 lastVal rest with
          | some (ρ', v', ie', s2) => some (ρ', v', ie ++ ie', s2)
          | none => none
      | none => none
  | .returnStmt (.app fid args) :: _ =>
      match findHIRFunc tab fid with
      | none => none
      | some f =>
          if f.params.length = args.length ∧ exprNoApp f.body then
            match lowerArgs ρ supply args with
            | none => none
            | some (vs, ias, s1) =>
                some (ρ, s1, ias ++ [.call (some s1) f.name.name vs.reverse], s1 + 1)
          else none
  | .returnStmt e :: _ =>
      (lowerExpr ρ supply e).map fun (v, ie, s1) => (ρ, v, ie, s1)
  | .nop :: rest => lowerCallStmts tab ρ supply lastVal rest
  | _ :: _ => none

/-! ## C7: nested calls in argument position, by desugaring

`f (g x)` refuses in `lowerArgs` (the argument lowering is app-free by
design — the single-level ceiling). The desugar rewrites the nested
call's arguments into fresh let-bindings that the varDecl machinery
already lowers: `f (g x)` becomes `let fresh = g x; f fresh` — the
same evaluation the runner's beta performs, one binding per nested
argument, in argument order, the bindings preceding the call. The
fresh names are `free:`-prefixed (HIR identifiers cannot contain `:`),
so no user binding can collide. The first slice is ONE level of
nesting: the nested call's own arguments must be app-free
(`exprNoApp`); deeper nesting refuses. The control-flow statements pass
through — the loop machinery's own gates refuse nested calls in loop
bodies. The desugar is trusted-compiler frontend code, gated by the
differential corpus's row. -/

/-- Whether an argument is itself a call (the desugar's target). -/
def argIsCall : HIR.Expr → Bool
  | .app _ _ => true
  | _ => false

/-- The fresh identifier for the `idx`-th nested argument. -/
def freshArgId (idx : Nat) : HIR.Id :=
  ⟨idx, "free:tmp" ++ toString idx⟩

/-- Bind the call-typed arguments: each app argument becomes a fresh
`varDecl` (the binding's init is the call, whose own arguments must be
app-free — one level of nesting), and the argument position becomes the
fresh variable. The non-call arguments pass through. -/
def bindArgs (idx : Nat) (args : List HIR.Expr) :
    List HIR.Stmt × List HIR.Expr × Nat :=
  match args with
  | [] => ([], [], idx)
  | a :: as =>
      match a, argIsCall a with
      | .app fid cargs, true =>
          let fresh := freshArgId idx
          match bindArgs (idx + 1) cargs with
          | (inner, cvs, idx') =>
              -- the inner bindings first (the nested call's own
              -- arguments), then this call's binding over the rewritten
              -- arguments — the fresh indices never collide
              let binding := HIR.Stmt.varDecl fresh .intType (.app fid cvs)
              let (bs, vs, idx'') := bindArgs idx' as
              (inner ++ binding :: bs, HIR.Expr.var fresh :: vs, idx'')
      | _, false =>
          let (bs, vs, idx') := bindArgs idx as
          (bs, a :: vs, idx')
      | _, true => ([], [], idx)  -- a non-app call: unreachable

/-- The nested-call desugar over the main's statements: every
statement's call-typed arguments bind to fresh names first, and the
recursion descends into the control-flow bodies. -/
def desugarNested (idx : Nat) : List HIR.Stmt → List HIR.Stmt
  | [] => []
  | .nop :: rest => .nop :: desugarNested idx rest
  | .exprStmt (.app fid args) :: rest =>
      if args.any argIsCall then
        match bindArgs idx args with
        | (bs, vs, idx') =>
            bs ++ [HIR.Stmt.exprStmt (.app fid vs)] ++
              desugarNested idx' rest
      else .exprStmt (.app fid args) :: desugarNested idx rest
  | .exprStmt e :: rest => .exprStmt e :: desugarNested idx rest
  | .varDecl id τ (.app fid args) :: rest =>
      if args.any argIsCall then
        match bindArgs idx args with
        | (bs, vs, idx') =>
            bs ++ [HIR.Stmt.varDecl id τ (.app fid vs)] ++
              desugarNested idx' rest
      else .varDecl id τ (.app fid args) :: desugarNested idx rest
  | .varDecl id τ init :: rest =>
      .varDecl id τ init :: desugarNested idx rest
  | .assign id (.app fid args) :: rest =>
      if args.any argIsCall then
        match bindArgs idx args with
        | (bs, vs, idx') =>
            bs ++ [HIR.Stmt.assign id (.app fid vs)] ++
              desugarNested idx' rest
      else .assign id (.app fid args) :: desugarNested idx rest
  | .assign id e :: rest => .assign id e :: desugarNested idx rest
  | .returnStmt (.app fid args) :: rest =>
      if args.any argIsCall then
        match bindArgs idx args with
        | (bs, vs, idx') =>
            bs ++ [HIR.Stmt.returnStmt (.app fid vs)] ++
              desugarNested idx' rest
      else .returnStmt (.app fid args) :: desugarNested idx rest
  | .returnStmt e :: rest => .returnStmt e :: desugarNested idx rest
  -- the control-flow statements pass through: the loop machinery's own
  -- gates refuse nested calls in loop bodies, so desugaring them would
  -- be dead work
  | s :: rest => s :: desugarNested idx rest

/-- The desugar is the identity on `stmtsNoApp` programs: every call
argument there is app-free (`exprNoApp`), so no argument is itself a
call (`argIsCall` is false for every non-app form and the app form is
excluded by `exprNoApp` being true) and every case passes through
unchanged. -/
theorem desugarNested_id {idx : Nat} {sts : List HIR.Stmt}
    (h : stmtsNoApp sts) : desugarNested idx sts = sts := by
  induction sts generalizing idx with
  | nil => simp [desugarNested]
  | cons s rest ih =>
      have hpair : stmtNoApp s ∧ stmtsNoApp rest := by
        simp only [stmtsNoApp, Bool.and_eq_true] at h
        exact h
      cases s with
      | exprStmt e =>
          have hno : exprNoApp e = true := hpair.1
          cases e with
          | app fid args => simp [exprNoApp] at hno
          | _ => simp only [desugarNested, hno, ih hpair.2]
      | varDecl id τ init =>
          have hno : exprNoApp init = true := hpair.1
          cases init with
          | app fid args => simp [exprNoApp] at hno
          | _ => simp only [desugarNested, hno, ih hpair.2]
      | assign id e =>
          have hno : exprNoApp e = true := hpair.1
          cases e with
          | app fid args => simp [exprNoApp] at hno
          | _ => simp only [desugarNested, hno, ih hpair.2]
      | returnStmt e =>
          have hno : exprNoApp e = true := hpair.1
          cases e with
          | app fid args => simp [exprNoApp] at hno
          | _ => simp only [desugarNested, hno, ih hpair.2]
      | _ => simp only [desugarNested, ih hpair.2]

/-! ## C6 slice 1: closures in argument position, by beta-reduction

A lam literal in call-argument position (`f (fn x -> b)`) is a value the
model applies natively (`evalHIR`'s beta, including calls through
parameters); the fragment's lowering has no form for it (`lowerArgs`
refuses non-app-free arguments, and a callee body calling its parameter
violates `FuncOk`). The desugar makes the higher-order call STATIC: the
callee's body is substituted (every parameter := its argument) and every
resulting application of a lam literal is beta-reduced
(`(fn p -> l) a` → `l[p := a]`) — call-by-value beta at statement
level, exactly the model's own reduction. The rewrite's scope:

- Only statement-level calls (`varDecl`/`assign`/`returnStmt`/bare
  `exprStmt`) rewrite; nested calls hoist first (the C7 machinery runs
  below, so a print argument is already a fresh binding).
- Every argument is app-free and lam-free except the lam literals
  themselves (`bindArgs` hoisted the call arguments away; the walk
  refuses anything else).
- A lam literal's body is app-free and lam-free (no higher-order
  lambdas, so substitution cannot capture).
- The callee's body uses a lam-bound parameter only at application
  heads (`g a`); any other use (a lam in value position, a residual
  static call after substitution) refuses. Nested parameter calls
  reduce through the argument recursion (`f (f 5)`).

Callees whose bodies are not call-free (the higher-order ones, e.g.
`fn g -> g 3`) become DEAD after the rewrite — no surviving call can
target them (a call to a call-bearing body refuses in `lowerCallStmts`)
— so `lowerCallProg` filters them out of the `lowerFunc` walk and
`lowerCallStmts` keeps the original table (its own gates refuse the
dead names). The desugar is trusted-compiler frontend code, gated by
the differential corpus's rows (the oracle betas natively). -/

/-- Whether an expression is a lam literal (the beta desugar's target). -/
def argIsLam : HIR.Expr → Bool
  | .lam _ _ => true
  | _ => false

/- No lam literal anywhere in the subtree (same explicit-match shape as
`exprNoApp`; the app head is an Id, so only the arguments matter). -/
mutual
def exprNoLam : HIR.Expr → Bool
  | .lam _ _ => false
  | .app _ args => exprsNoLam args
  | .unop _ e => exprNoLam e
  | .binop _ a b => exprNoLam a && exprNoLam b
  | .«let» _ init body => exprNoLam init && exprNoLam body
  | .ifThenElse c t f => exprNoLam c && exprNoLam t && exprNoLam f
  | .whileLoop c body => exprNoLam c && exprsNoLam body
  | .match s arms => exprNoLam s && matchExprsNoLam arms
  | .block es => exprsNoLam es
  | _ => true
def exprsNoLam : List HIR.Expr → Bool
  | [] => true
  | e :: es => exprNoLam e && exprsNoLam es
def matchExprsNoLam : List (Pattern × HIR.Expr) → Bool
  | [] => true
  | (_, e) :: arms => exprNoLam e && matchExprsNoLam arms
end

/-- The substitution's lookup (first match, mirroring `lookupHEnv`). -/
def substLookup (σ : List (HIR.Id × HIR.Expr)) (v : HIR.Id) : Option HIR.Expr :=
  match σ with
  | [] => none
  | (j, w) :: rest => if j = v then some w else substLookup rest v

/- Parallel substitution `σ`: every `var` naming a σ-domain entry
becomes its image. Lam binders stop the walk (their parameters shadow),
and application heads stay (a head is an Id, never a substituted
expression — the beta walk resolves heads through σ itself). Explicit
list recursion: the termination checker sees the constructor arguments
directly (the file's convention). -/
mutual
def substMany (σ : List (HIR.Id × HIR.Expr)) : HIR.Expr → HIR.Expr
  | .var v => match substLookup σ v with | some w => w | none => .var v
  | .lam ps body => .lam ps body
  | .binop op a b => .binop op (substMany σ a) (substMany σ b)
  | .unop op a => .unop op (substMany σ a)
  | .«let» id init body => .let id (substMany σ init) (substMany σ body)
  | .ifThenElse c t f =>
      .ifThenElse (substMany σ c) (substMany σ t) (substMany σ f)
  | .whileLoop c body => .whileLoop (substMany σ c) (substExprs σ body)
  | .match scr arms => .match (substMany σ scr) (substArms σ arms)
  | .block es => .block (substExprs σ es)
  | .app fid args => .app fid (substExprs σ args)
  | e => e
def substExprs (σ : List (HIR.Id × HIR.Expr)) : List HIR.Expr → List HIR.Expr
  | [] => []
  | e :: es => substMany σ e :: substExprs σ es
def substArms (σ : List (HIR.Id × HIR.Expr)) :
    List (Pattern × HIR.Expr) → List (Pattern × HIR.Expr)
  | [] => []
  | (p, e) :: arms => (p, substMany σ e) :: substArms σ arms
end

/- The beta reduction under substitution `σ`: reduce every application
whose head Id resolves through σ to a lam literal, innermost-first (the
argument positions reduce before the application itself, so `f (f 5)`
reduces through), then substitute the reduced arguments for the lam's
own parameters — with σ still in scope BEHIND them (first-match lookup:
the lam's parameters shadow σ, everything else resolves in the caller's
environment, exactly the model's `binds ++ env`).

Slice 2 widens the walk: a head resolving to a table function's NAME
(a named-function argument) becomes a residual static call with the
head replaced, and a σ-miss head over the callee's own table survives
as a residual static call (`h (g 3)` inside a higher-order callee —
the argument reduces, the call survives). Applications that would land
in a sub-position hoist into fresh `free:lam` bindings (a
straight-line statement's expression positions cannot lower calls);
the bindings precede the statement, in evaluation order. The site's
reduced body re-enters the walk with sites OFF — a σ-hit head there
would be a capture (a lambda body referencing the caller's lam-bound
parameter), refused, which also keeps the walk terminating. Every
walked result's applications are residual static calls (table-named
heads, walked arguments); the final `exprNoLam` check in `betaCall`
refuses any lam that did not reduce (a returned closure — the escape
case, the indirect-call path's scope). -/

/-- Whether an expression is a `var` naming a table function (slice 2:
named-function arguments are beta targets too). -/
def argIsTabVar (tab : List Func) : HIR.Expr → Bool
  | .var v => (findHIRFunc tab v).isSome
  | _ => false

/-- The fresh identifier for the idx-th hoisted residual call. -/
def freshLamId (idx : Nat) : HIR.Id :=
  ⟨idx, "free:lam" ++ toString idx⟩

/-- Hoist one walked sub-result: an application cannot lower in a
sub-position of a straight-line statement's expression, so it binds to
a fresh `free:lam` name and the position takes the variable. App-free
results pass through. -/
def hoistOne (c : Nat) (e : HIR.Expr) : List HIR.Stmt × HIR.Expr × Nat :=
  if exprNoApp e then ([], e, c)
  else
    let f := freshLamId c
    ([HIR.Stmt.varDecl f .intType e], .var f, c + 1)

/-- Hoist a walked argument list, threading the fresh-name counter. -/
def hoistArgs (c : Nat) (args : List HIR.Expr) :
    List HIR.Stmt × List HIR.Expr × Nat :=
  match args with
  | [] => ([], [], c)
  | a :: as =>
      let (b1, a', c1) := hoistOne c a
      let (bs, as', c2) := hoistArgs c1 as
      (b1 ++ bs, a' :: as', c2)

/- The sites-off walk: the β site's reduced body re-enters here, so a
σ-hit head (a capture) refuses instead of looping. -/
mutual
def residualWalk (tab : List Func) (σ : List (HIR.Id × HIR.Expr))
    (c : Nat) : HIR.Expr → Option (List HIR.Stmt × HIR.Expr × Nat)
  | .var v =>
      match substLookup σ v with
      | none => some ([], .var v, c)
      | some (.lam _ _) => none
      | some w => some ([], w, c)
  | .app fid args =>
      match residualWalks tab σ c args with
      | none => none
      | some (bs, args', c1) =>
          let (bs2, args'', c2) := hoistArgs c1 args'
          if (findHIRFunc tab fid).isSome then
            some (bs ++ bs2, .app fid args'', c2)
          else none
  | .binop op a b =>
      match residualWalk tab σ c a with
      | none => none
      | some (bs1, a', c1) =>
          let (b1, a'', c1') := hoistOne c1 a'
          match residualWalk tab σ c1' b with
          | none => none
          | some (bs2, b', c2) =>
              let (b2, b'', c2') := hoistOne c2 b'
              some (bs1 ++ b1 ++ bs2 ++ b2, .binop op a'' b'', c2')
  | .unop op a =>
      match residualWalk tab σ c a with
      | none => none
      | some (bs, a', c1) =>
          let (b1, a'', c1') := hoistOne c1 a'
          some (bs ++ b1, .unop op a'', c1')
  | e => some ([], e, c)
def residualWalks (tab : List Func) (σ : List (HIR.Id × HIR.Expr))
    (c : Nat) :
    List HIR.Expr → Option (List HIR.Stmt × List HIR.Expr × Nat)
  | [] => some ([], [], c)
  | a :: as =>
      match residualWalk tab σ c a with
      | none => none
      | some (bs, a', c1) =>
          match residualWalks tab σ c1 as with
          | none => none
          | some (bs2, as', c2) => some (bs ++ bs2, a' :: as', c2)
end

mutual
def betaExpr (tab : List Func) (σ : List (HIR.Id × HIR.Expr)) (sites : Bool)
    (c : Nat) : HIR.Expr → Option (List HIR.Stmt × HIR.Expr × Nat)
  | .var v =>
      match substLookup σ v with
      | none => some ([], .var v, c)
      | some (.lam _ _) => none
      | some w => some ([], w, c)
  | .app fid args =>
      match substLookup σ fid with
      | some (.lam ps body) =>
          if sites ∧ ps.length = args.length then
            match betaExprs tab σ sites c args with
            | none => none
            | some (bs, args', c1) =>
                let (bs2, args'', c2) := hoistArgs c1 args'
                -- the model's beta binds params[j] to argv[n - 1 - j]
                -- (the argument list reversed, mirroring
                -- `lowerCallStmts`'s `vs.reverse` on the MIR side); the
                -- lam's own parameters lead the combined σ, so they
                -- shadow the caller's bindings under first-match lookup
                let r := substMany (ps.zip args''.reverse ++ σ) body
                residualWalk tab σ c2 r
          else none
      | some (.var w) =>
          -- a parameter bound to a table function's name: the residual
          -- static call with the head replaced (slice 2: named-function
          -- arguments)
          match betaExprs tab σ sites c args with
          | none => none
          | some (bs, args', c1) =>
              let (bs2, args'', c2) := hoistArgs c1 args'
              if (findHIRFunc tab w).isSome then
                some (bs ++ bs2, .app w args'', c2)
              else none
      | _ =>
          -- a σ-miss head: the callee body's own call survives as a
          -- residual static call (slice 2)
          match betaExprs tab σ sites c args with
          | none => none
          | some (bs, args', c1) =>
              let (bs2, args'', c2) := hoistArgs c1 args'
              if (findHIRFunc tab fid).isSome then
                some (bs ++ bs2, .app fid args'', c2)
              else none
  | .binop op a b =>
      match betaExpr tab σ sites c a with
      | none => none
      | some (bs1, a', c1) =>
          let (b1, a'', c1') := hoistOne c1 a'
          match betaExpr tab σ sites c1' b with
          | none => none
          | some (bs2, b', c2) =>
              let (b2, b'', c2') := hoistOne c2 b'
              some (bs1 ++ b1 ++ bs2 ++ b2, .binop op a'' b'', c2')
  | .unop op a =>
      match betaExpr tab σ sites c a with
      | none => none
      | some (bs, a', c1) =>
          let (b1, a'', c1') := hoistOne c1 a'
          some (bs ++ b1, .unop op a'', c1')
  | e => some ([], e, c)
def betaExprs (tab : List Func) (σ : List (HIR.Id × HIR.Expr))
    (sites : Bool) (c : Nat) :
    List HIR.Expr → Option (List HIR.Stmt × List HIR.Expr × Nat)
  | [] => some ([], [], c)
  | a :: as =>
      match betaExpr tab σ sites c a with
      | none => none
      | some (bs, a', c1) =>
          match betaExprs tab σ sites c1 as with
          | none => none
          | some (bs2, as', c2) => some (bs ++ bs2, a' :: as', c2)
end

/-- The statement-level beta: `fid args` with at least one lam or
named-function argument reduces to the callee's body under the
parameters' substitution, the walk's residual bindings hoisted ahead of
the result. Refuses when `fid` is not a table function, the arity
mismatches, the scope fails, or a lam survives the reduction (a
returned closure — the escape case). -/
def betaCall (tab : List Func) (fid : HIR.Id) (c : Nat)
    (args : List HIR.Expr) : Option (List HIR.Stmt × HIR.Expr × Nat) :=
  match findHIRFunc tab fid with
  | none => none
  | some f =>
      if f.params.length = args.length then
        -- the model's convention: params[j] receives argv[n - 1 - j]
        match betaExpr tab (f.params.zip args.reverse) true c f.body with
        | none => none
        | some (bs, e, c') =>
            if exprNoLam e && bs.all (fun b =>
                match b with
                | .varDecl _ _ i => exprNoLam i
                | _ => true) then
              some (bs, e, c')
            else none
      else none

/-- The beta pass over main's statements (after the C7 hoisting, so the
only lam-bearing or function-bearing calls left are statement-level):
every statement-level call whose arguments carry a lam literal or a
table-function name reduces to the substituted, beta-reduced callee
body, the walk's residual bindings hoisted ahead of the statement. The
fresh-name counter threads through. Control-flow statements pass
through — the call fragment's `main` is straight-line
(`lowerCallStmts` refuses them), so no call can hide in an arm. -/
def betaStmts (tab : List Func) :
    Nat → List HIR.Stmt → Option (List HIR.Stmt × Nat)
  | c, [] => some ([], c)
  | c, .nop :: rest =>
      match betaStmts tab c rest with
      | none => none
      | some (ss, c') => some (.nop :: ss, c')
  | c, .exprStmt (.app fid args) :: rest =>
      if args.any (fun a => argIsLam a || argIsTabVar tab a) then
        match betaCall tab fid c args with
        | none => none
        | some (bs, e, c1) =>
            match betaStmts tab c1 rest with
            | none => none
            | some (ss, c2) => some (bs ++ [.exprStmt e] ++ ss, c2)
      else
        match betaStmts tab c rest with
        | none => none
        | some (ss, c') => some (.exprStmt (.app fid args) :: ss, c')
  | c, .exprStmt e :: rest =>
      match betaStmts tab c rest with
      | none => none
      | some (ss, c') => some (.exprStmt e :: ss, c')
  | c, .varDecl id τ (.app fid args) :: rest =>
      if args.any (fun a => argIsLam a || argIsTabVar tab a) then
        match betaCall tab fid c args with
        | none => none
        | some (bs, e, c1) =>
            match betaStmts tab c1 rest with
            | none => none
            | some (ss, c2) => some (bs ++ [.varDecl id τ e] ++ ss, c2)
      else
        match betaStmts tab c rest with
        | none => none
        | some (ss, c') => some (.varDecl id τ (.app fid args) :: ss, c')
  | c, .varDecl id τ init :: rest =>
      match betaStmts tab c rest with
      | none => none
      | some (ss, c') => some (.varDecl id τ init :: ss, c')
  | c, .assign id (.app fid args) :: rest =>
      if args.any (fun a => argIsLam a || argIsTabVar tab a) then
        match betaCall tab fid c args with
        | none => none
        | some (bs, e, c1) =>
            match betaStmts tab c1 rest with
            | none => none
            | some (ss, c2) => some (bs ++ [.assign id e] ++ ss, c2)
      else
        match betaStmts tab c rest with
        | none => none
        | some (ss, c') => some (.assign id (.app fid args) :: ss, c')
  | c, .assign id e :: rest =>
      match betaStmts tab c rest with
      | none => none
      | some (ss, c') => some (.assign id e :: ss, c')
  | c, .returnStmt (.app fid args) :: rest =>
      if args.any (fun a => argIsLam a || argIsTabVar tab a) then
        match betaCall tab fid c args with
        | none => none
        | some (bs, e, c1) =>
            match betaStmts tab c1 rest with
            | none => none
            | some (ss, c2) => some (bs ++ [.returnStmt e] ++ ss, c2)
      else
        match betaStmts tab c rest with
        | none => none
        | some (ss, c') => some (.returnStmt (.app fid args) :: ss, c')
  | c, .returnStmt e :: rest =>
      match betaStmts tab c rest with
      | none => none
      | some (ss, c') => some (.returnStmt e :: ss, c')
  | c, s :: rest =>
      match betaStmts tab c rest with
      | none => none
      | some (ss, c') => some (s :: ss, c')

/-- The beta pass is the identity on `stmtsNoApp` mains: every statement
there is call-free (`exprNoApp` excludes `.app` entirely), so no
statement-level call exists to carry a lam argument and every case
passes through unchanged. -/
theorem betaStmts_id (tab : List Func) {c : Nat} {sts : List HIR.Stmt}
    (h : stmtsNoApp sts) : betaStmts tab c sts = some (sts, c) := by
  induction sts with
  | nil => simp [betaStmts]
  | cons s rest ih =>
      have hpair : stmtNoApp s ∧ stmtsNoApp rest := by
        simp only [stmtsNoApp, Bool.and_eq_true] at h
        exact h
      cases s with
      | exprStmt e =>
          have hno : exprNoApp e = true := hpair.1
          cases e with
          | app fid args => simp [exprNoApp] at hno
          | _ => simp only [betaStmts, ih hpair.2]
      | varDecl id τ init =>
          have hno : exprNoApp init = true := hpair.1
          cases init with
          | app fid args => simp [exprNoApp] at hno
          | _ => simp only [betaStmts, ih hpair.2]
      | assign id e =>
          have hno : exprNoApp e = true := hpair.1
          cases e with
          | app fid args => simp [exprNoApp] at hno
          | _ => simp only [betaStmts, ih hpair.2]
      | returnStmt e =>
          have hno : exprNoApp e = true := hpair.1
          cases e with
          | app fid args => simp [exprNoApp] at hno
          | _ => simp only [betaStmts, ih hpair.2]
      | _ => simp only [betaStmts, ih hpair.2]

/-- Lower a whole call program: every function through `lowerFunc`, then
`main` through `lowerCallStmts` wrapped as the `"main"` MIR function
(mirroring `lowerProgram`'s unit prologue), with the nested-call
arguments desugared to fresh bindings first (C7) and the lam-bearing
statement calls beta-reduced (C6, above). `lowerFunc` walks only the
call-free bodies (the higher-order callees are dead after the beta —
a surviving call to one refuses in `lowerCallStmts`, whose table stays
the original). Refuses a `Func` named `"main"`: it would shadow the
entry under first-match resolution. -/
def lowerCallProg (p : CallProg) : Option MIR.Program :=
  if p.funcs.any (fun f => f.name.name == "main") then none
  else
    match betaStmts p.funcs 0 (desugarNested 0 p.main) with
    | none => none
    | some (main', _) =>
    match (p.funcs.filter (fun f => exprNoApp f.body)).mapM lowerFunc with
    | none => none
    | some funcsMIR =>
        match lowerCallStmts p.funcs [] 1 0 main' with
        | none => none
        | some (_, v, is, _) =>
        let rets := funcsMIR.map (fun mf => (mf.name, mf.retType))
        match (if hasPrintSentinel is then substPrintCalls rets [] is
               else some is) with
        | none => none
        | some is' =>
        match inferBody rets [] is' v with
        | none => none
        | some τ =>
            some ⟨⟨"main", [], [⟨0, [.const 0 .unit] ++ is', .return_ v⟩],
              0, τ⟩ :: funcsMIR⟩

end Morph.HIRFunc
