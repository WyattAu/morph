/- Copyright 2024-2025 The Morph Project Authors
SPDX-License-Identifier: Apache-2.0
-/

import Morph.Syntax
import Morph.MIR
import Morph.HIRToMIR

/-! # The store fragment's lowering (ADR-043, slice 5's front half)

HIR has no ref constructors (`HIRLower.toHIRAt` refuses all five), so a
ref-bearing program cannot reach MIR through the HIR path. This module
lowers the *store fragment* straight from the surface AST to MIR:
straight-line `let`/`assign`/expression statements whose expressions are
int literals, int arithmetic, or the five ref forms (after the surface
desugaring below). Statements after a `return` are dead and `return`'s
value is the program's (mirroring `HIRToMIR.lowerStmts`); control flow,
`match`, and `refCast` refuse (`refCast` waits for the MIR cast
instruction).

The evidence is the store corpus's native agreement
(`tests/codegen/store-native.sh`): the Lean oracle is `runProgramStore`
(the verified `evalStore` over the `Memory` authority, ADR-039), and the
artifact's `morph_ref_*` calls must agree. The MIR→CLIF arms carry their
own agreement lemmas (ADR-043 slice 3); this lowering is the trusted
compiler's front half, gated by the differential exactly like the rest
of the frontend. Programs *without* ref forms never take this path
(`Driver.buildClif` gates on `progHasRef`), so the proved Stage-B
lowering keeps its provenance. -/

namespace Morph.StoreLower

open Morph Morph.Syntax Morph.Core

/-- The register file: name → register, most recent binding first. -/
def regOf : List (String × MIR.ValId) → String → Option MIR.ValId
  | [], _ => none
  | (n, v) :: rest, x => if n = x then some v else regOf rest x

/-- Lower one expression: the instructions computing it, the register
holding its value, and the next free register. Register `0` is the unit
prologue's, so user registers start at `1`. The value of an effect-only
form (`refStore`/`refFree`) is register `0` — unit, exactly the oracle's
result, and `emitBlock` refuses to return the prologue's own register
(the D-4 print gate), so an effect-only program value refuses the same
way the oracle's unprintable unit does. -/
def lowerExpr (ρ : List (String × MIR.ValId)) (supply : Nat) :
    Expr → Option (List MIR.Instr × MIR.ValId × Nat)
  | .lit (.int n) => some ([.const supply (.int n)], supply, supply + 1)
  | .fvar x => (regOf ρ x).map fun r => ([], r, supply)
  | .unop op e =>
      match Morph.HIRToMIR.toUnOp op, lowerExpr ρ supply e with
      | some u, some (is, r, s) =>
          some (is ++ [.unop s u r (Morph.HIRToMIR.unopTyp u)], s, s + 1)
      | _, _ => none
  | .binop op a b =>
      match Morph.HIRToMIR.toBinOp op, lowerExpr ρ supply a with
      | some bo, some (is1, r1, s1) =>
          match lowerExpr ρ s1 b with
          | some (is2, r2, s2) =>
              some (is1 ++ is2 ++ [.binop s2 bo r1 r2
                (Morph.HIRToMIR.binopTyp bo)], s2, s2 + 1)
          | none => none
      | _, _ => none
  -- ADR-043: the ref forms lower to the MIR memory instructions. The
  -- allocation size is the type's layout (computed by the CLIF arm), the
  -- capability rides the instruction (the store step checks the block's
  -- rights through the authority, like the oracle's accessors), and the
  -- size expression still lowers (the oracle requires it to evaluate).
  -- The dst is the next free register after the operands (HIRToMIR's
  -- convention), so no destination collides with an operand register.
  | .refCreate size cap τ =>
      match lowerExpr ρ supply size with
      | some (is, _, s) => some (is ++ [.alloc s cap τ], s, s + 1)
      | none => none
  | .refLoad loc =>
      match lowerExpr ρ supply loc with
      | some (is, rl, s) => some (is ++ [.load s rl .iso], s, s + 1)
      | none => none
  | .refStore loc val _τ =>
      match lowerExpr ρ supply loc with
      | some (is1, rl, s1) =>
          match lowerExpr ρ s1 val with
          | some (is2, rv, s2) =>
              some (is1 ++ is2 ++ [.store rl rv .iso], 0, s2)
          | none => none
      | none => none
  | .refFree loc =>
      match lowerExpr ρ supply loc with
      | some (is, rl, s) => some (is ++ [.free rl], 0, s)
      | none => none
  -- `refCast` lowers only in statement position (its value is the
  -- status, not the reference); every other expression form is outside
  -- the fragment.
  | _ => none

/-- Lower a statement sequence: the instructions, then the register
holding the program's value — the last expression statement's, with a
`return` short-circuiting the rest (mirroring `HIRToMIR.lowerStmts`).
Bindings shadow (the register file is consulted most-recent-first). -/
def lowerStmts (ρ : List (String × MIR.ValId)) (supply v : Nat) :
    List Stmt → Option (List MIR.Instr × MIR.ValId)
  | [] => some ([], v)
  | .nop :: rest => lowerStmts ρ supply v rest
  -- ADR-042's attenuation, statement position: the cast lowers with a
  -- dead destination (the status register — the capability's code). The
  -- oracle's cast *value* is the attenuated reference, so a program whose
  -- value is a bare cast (or that uses the cast's value as a reference)
  -- refuses here instead of diverging: the reference never crosses the
  -- ABI as a cast result.
  | .exprStmt (.refCast loc cap) :: rest =>
      match lowerExpr ρ supply loc with
      | none => none
      | some (is, rl, s) =>
          match lowerStmts ρ (s + 1) 0 rest with
          | none => none
          | some (is', r') => some (is ++ [.cast s rl cap] ++ is', r')
  | .exprStmt e :: rest =>
      match lowerExpr ρ supply e with
      | none => none
      | some (is, r, s) =>
          match lowerStmts ρ s r rest with
          | none => none
          | some (is', r') => some (is ++ is', r')
  | .varDecl x _ init :: rest =>
      match lowerExpr ρ supply init with
      | none => none
      | some (is, r, s) =>
          match lowerStmts ((x.name, r) :: ρ) s v rest with
          | none => none
          | some (is', r') => some (is ++ is', r')
  | .assign x e :: rest =>
      match lowerExpr ρ supply e with
      | none => none
      | some (is, r, s) =>
          match lowerStmts ((x.name, r) :: ρ) s v rest with
          | none => none
          | some (is', r') => some (is ++ is', r')
  | .returnStmt e :: _ =>
      (lowerExpr ρ supply e).map fun (is, r, _) => (is, r)
  | _ :: _ => none

/-- Lower a store-fragment program to a single-block MIR function, in
exactly `HIRToMIR.lowerProgram`'s shape: register `0` is the unit
prologue, user registers start at `1`, the entry block returns the
program's value, and `retType` is unchecked metadata. -/
def lowerProgram (prog : Syntax.Program) : Option MIR.Func :=
  match lowerStmts [] 1 0 prog.stmts with
  | some (is, v) =>
      some ⟨"main", [], [⟨0, [.const 0 .unit] ++ is, .return_ v⟩], 0, .unitType⟩
  | none => none

/-! ## The surface desugaring

The parser produces the five ref forms as applications of bare fvars
(`app (fvar "refCreate") [size, cap, typ]`); the AST's ref constructors
carry the capability and the type as direct values. This is the same
desugaring the store runner uses (`Driver.runProgramStore`), shared here
so the oracle and the compiler see identical ASTs. -/

def capOfFvar : Expr → Option Capability
  | .fvar "iso" => some .iso
  | .fvar "val" => some .val
  | .fvar "ref" => some .ref
  | _ => none

def typOfFvar : Expr → Option Typ
  | .fvar "int" => some .intType
  | .fvar "bool" => some .boolType
  | .fvar "string" => some .stringType
  | _ => none

def desugarRef : Expr → Expr
  | .app (.fvar "refCreate") [size, cap, typ] =>
      match capOfFvar cap, typOfFvar typ with
      | some c, some t => .refCreate (desugarRef size) c t
      | _, _ => .app (.fvar "refCreate") [desugarRef size, cap, typ]
  | .app (.fvar "refLoad") [loc] => .refLoad (desugarRef loc)
  | .app (.fvar "refStore") [loc, val, typ] =>
      match typOfFvar typ with
      | some t => .refStore (desugarRef loc) (desugarRef val) t
      | none => .app (.fvar "refStore") [desugarRef loc, desugarRef val, typ]
  | .app (.fvar "refFree") [loc] => .refFree (desugarRef loc)
  | .app (.fvar "refCast") [loc, cap] =>
      match capOfFvar cap with
      | some c => .refCast (desugarRef loc) c
      | none => .app (.fvar "refCast") [desugarRef loc, cap]
  | .app f args => .app (desugarRef f) (args.map desugarRef)
  | .binop op a b => .binop op (desugarRef a) (desugarRef b)
  | .unop op a => .unop op (desugarRef a)
  | .let_ init body => .let_ (desugarRef init) (desugarRef body)
  | .ifThenElse c t f =>
      .ifThenElse (desugarRef c) (desugarRef t) (desugarRef f)
  | e => e

def desugarStmt : Stmt → Stmt
  | .exprStmt e => .exprStmt (desugarRef e)
  | .varDecl x t e => .varDecl x t (desugarRef e)
  | .assign x e => .assign x (desugarRef e)
  | .returnStmt e => .returnStmt (desugarRef e)
  | s => s

/-- Desugar a whole program's statements. -/
def desugarProg (prog : Syntax.Program) : Syntax.Program :=
  { prog with stmts := prog.stmts.map desugarStmt }

/-! ## The ref-form detection

The gate that keeps the proved Stage-B path's provenance: only programs
that actually mention a ref form (after desugaring) take the store
lowering; everything else goes through HIR as before.

The check is *head-position only* — the same fragment the oracle's
`evalStore` accepts: a non-ref head falls to the pure evaluator, which
cannot see the store, so a ref form nested under a non-ref head (say
`refLoad r + 1`) is stuck in the oracle and refuses in the HIR path
(the unknown call); both sides refuse, consistently. Ref forms nested
under a *ref* head (`refCreate (refLoad q) iso int`) descend through
`evalStore` on both sides and lower here. -/

def exprHeadHasRef : Expr → Bool
  | .refCreate .. => true
  | .refLoad .. => true
  | .refStore .. => true
  | .refFree .. => true
  | .refCast .. => true
  | _ => false

def stmtHasRef : Stmt → Bool
  | .exprStmt e => exprHeadHasRef e
  | .varDecl _ _ e => exprHeadHasRef e
  | .assign _ e => exprHeadHasRef e
  | .returnStmt e => exprHeadHasRef e
  | .whileLoop c _ => exprHeadHasRef c
  | .doWhile c _ => exprHeadHasRef c
  | .ifStmt c _ _ => exprHeadHasRef c
  | .matchStmt s _ => exprHeadHasRef s
  | _ => false

/-- Does the (desugared) program mention a ref form at a statement
expression head? -/
def progHasRef (prog : Syntax.Program) : Bool :=
  prog.stmts.any stmtHasRef

end Morph.StoreLower
