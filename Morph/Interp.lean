/- Copyright 2024-2025 The Morph Project Authors
SPDX-License-Identifier: Apache-2.0
-/

import Morph.Executable

/-!
# The statement interpreter

Loop 74. The expression evaluator (`Morph.Executable`) is total and
kernel-transparent, but it evaluates one expression; a Morph *program* is a
sequence of statements. This module runs `Program`/`Stmt` over the same
evaluator, with statement variables bound by name in the `Context.fvs`
environment — exactly the representation `parseStmt` targets (expression-level
binders keep their de Bruijn scope inside `let .. in` and `fn .. ->`).

The environment threads through everything: a declaration pushes a binding,
an assignment updates the innermost one, and a loop body's environment is the
next iteration's starting environment (which is what makes
`while (i < 5) { let i = i + 1; }` terminate).

Totality: statement-level recursion (including `while` iterations) is bounded
by an explicit fuel that every step consumes; exhaustion is `Flow.stuck`, not
divergence. The driver composes `parseProgram` + `runProgram`.
-/

namespace Morph.Interp

open Morph.Syntax Morph.Executable

/-- The statement machine's outcome. -/
inductive Flow where
  | value : Expr → Flow
  | returned : Expr → Flow
  | broke : Flow
  | continued : Flow
  | stuck : Flow
  deriving Repr, BEq
/-- What one statement sequence did, paired with the final environment. -/
abbrev Ran := Flow × List (String × Expr)


def isStuck : Flow → Bool | .stuck => true | _ => false
def isValue : Flow → Bool | .value _ => true | _ => false

/-- The expression context for the current environment: statement variables
are free-name bindings; the de Bruijn stack is empty at statement level. -/
def ctxOf (env : List (String × Expr)) : Context :=
  { bvs := [], fvs := env }

/-- Replace the innermost binding of `x`. Assignment never introduces a name:
assigning to an undeclared variable leaves the environment unchanged (and the
variable stays stuck on later reads). -/
def updateBinding : List (String × Expr) → String → Expr → List (String × Expr)
  | [], _, _ => []
  | (n, w) :: rest, x, v =>
      if n == x then (n, v) :: rest else (n, w) :: updateBinding rest x v

/-- A loop's own value is unit; remember the sequence's last expression
instead (an expression statement after the loop keeps its value). -/
def Flow.replace : Flow → Expr → Flow
  | .value _, u => .value u
  | f, _ => f

/-- Render a value the way `morph run` prints it — the same rendering the
runtime's `morph_print_*` symbols use, which is exactly what the native
differential compares byte for byte. Lives here (not in the driver) so
the print builtin can render with it while staying pure. -/
def renderValue : Core.Value → String
  | .int n => toString n
  | .bool b => toString b
  | .string s => s
  | .float f => toString f
  | .unit => "()"
  | .undef => "undef"
  | .none => "none"
  | .some v => s!"some ({renderValue v})"
  | .ok v => s!"ok ({renderValue v})"
  | .err v => s!"err ({renderValue v})"
  | .tuple_ vs => s!"({String.intercalate ", " (vs.map renderValue)})"
  | .array_ vs => s!"[{String.intercalate ", " (vs.map renderValue)}]"
  | .loc n => s!"loc {n}"
  | .pointer p => reprStr p
  | .closure f l => s!"<closure {f}@{l}>"

/-- The hidden binding the print builtin appends to: one rendered line per
call, newline-terminated. `morph run` lifts it into the outcome ahead of
the program's value — the same order the native runner prints in. -/
def printLogKey : String := "_morph_prints"

/-- Append one printed line to the run's output log (an ordinary binding in
the statement environment — no interpreter state changes shape). -/
def withPrint (env : List (String × Expr)) (v : Core.Value) : List (String × Expr) :=
  let old := match env.find? (fun p => p.1 == printLogKey) with
    | some (_, .lit (.string s)) => s
    | _ => ""
  (printLogKey, .lit (.string (old ++ renderValue v ++ "\n"))) ::
    (env.filter fun p => p.1 != printLogKey)

/-- The hidden binding the read builtin pops from: the runner seeds it
with the run's input lines (newline-separated); an exhausted log reads
the empty string (EOF). -/
def readLogKey : String := "_morph_reads"

/-- Pop one line off the run's input log, returning it with the
remaining log. -/
def readLineOf (env : List (String × Expr)) : String × List (String × Expr) :=
  match env.find? (fun p => p.1 == readLogKey) with
  | some (_, .lit (.string s)) =>
      match s.splitOn "\n" with
      | first :: rest =>
          (first, (readLogKey, .lit (.string (String.intercalate "\n" rest))) ::
            (env.filter fun p => p.1 != readLogKey))
      | [] => ("", env)
  | _ => ("", env)

/-- The read builtin's step: an unbound zero-actual `read` evaluates to
the next input line. `none` = not a read step, so the statement
evaluates normally. -/
def readStep (env : List (String × Expr)) (e : Expr) :
    Option (String × List (String × Expr)) :=
  match e with
  | .app (.fvar x) [_arg] =>
      if x = "read" ∧ (env.find? (fun p => p.1 == x)).isNone then
        some (readLineOf env)
      else none
  | _ => none

/-- The print builtin's step: an unbound `print` (a bound one is the user's
function and evaluates normally) applied to exactly one argument, whose
value renders into the output log. `none` = not a print step, so the
statement evaluates normally. -/
def printStep (env : List (String × Expr)) (e : Expr) : Option (List (String × Expr)) :=
  match e with
  | .app (.fvar x) [arg] =>
      if x = "print" ∧ (env.find? (fun p => p.1 == x)).isNone then
        match eval (ctxOf env) arg with
        | some (.lit w) => some (withPrint env w)
        | _ => none
      else none
  | _ => none

/-- The str builtin's step: an unbound one-actual `str` renders its
argument into a string value (the same renderings the printer uses —
ints in decimal). `none` = not a str step, so the declaration evaluates
normally. -/
def strStep (env : List (String × Expr)) (e : Expr) : Option String :=
  match e with
  | .app (.fvar x) [arg] =>
      if x = "str" ∧ (env.find? (fun p => p.1 == x)).isNone then
        match eval (ctxOf env) arg with
        | some (.lit w) => some (renderValue w)
        | _ => none
      else none
  | _ => none

/-- The concat builtin's step: an unbound two-actual `concat` whose
actuals evaluate to string values concatenates them. `none` = not a
concat step. -/
def concatStep (env : List (String × Expr)) (e : Expr) : Option String :=
  match e with
  | .app (.fvar x) [argA, argB] =>
      if x = "concat" ∧ (env.find? (fun p => p.1 == x)).isNone then
        match eval (ctxOf env) argA, eval (ctxOf env) argB with
        | some (.lit (.string sa)), some (.lit (.string sb)) => some (sa ++ sb)
        | _, _ => none
      else none
  | _ => none

/-- The len builtin's step: an unbound one-actual `len` whose actual
evaluates to a string value yields its UTF-8 byte count (the same
count the runtime's ABI works in). `none` = not a len step. -/
def lenStep (env : List (String × Expr)) (e : Expr) : Option Expr :=
  match e with
  | .app (.fvar x) [arg] =>
      if x = "len" ∧ (env.find? (fun p => p.1 == x)).isNone then
        match eval (ctxOf env) arg with
        | some (.lit (.string s)) => some (.lit (.int (s.utf8ByteSize)))
        | _ => none
      else none
  | _ => none

/-- The UTF-8 bytes of one character (the standard 1-4 byte shapes; the
same encoding the encoder's `utf8Bytes` materializes and the runtime's
string table stores — duplicated here because the runner sits below the
encoder's imports). -/
def charUtf8Bytes (c : Char) : List Nat :=
  let cp := c.toNat
  if cp < 0x80 then [cp]
  else if cp < 0x800 then
    [0xC0 + cp / 64, 0x80 + cp % 64]
  else if cp < 0x10000 then
    [0xE0 + cp / 4096, 0x80 + (cp / 64) % 64, 0x80 + cp % 64]
  else
    [0xF0 + cp / 262144, 0x80 + (cp / 4096) % 64, 0x80 + (cp / 64) % 64,
      0x80 + cp % 64]

/-- The UTF-8 byte view of a string. -/
def strBytesView (s : String) : List Nat := s.data.flatMap charUtf8Bytes

/-- Whether a byte list starts with the needle. -/
def bytesStartWith (hay : List Nat) (needle : List Nat) : Bool :=
  match needle with
  | [] => true
  | n :: ns =>
      match hay with
      | [] => false
      | h :: hs => n == h && bytesStartWith hs ns

/-- The byte index of the first occurrence of `needle` in `hay`, or -1
when absent; the empty needle occurs at index 0. -/
def strFindIdx (hay : List Nat) (needle : List Nat) : Int :=
  match hay with
  | [] => if needle.isEmpty then 0 else -1
  | h :: hs =>
      if bytesStartWith (h :: hs) needle then 0
      else
        match strFindIdx hs needle with
        | -1 => -1
        | k => k + 1

/-- The slice builtin's step: an unbound three-actual `slice` whose hay
evaluates to a string value and whose bounds evaluate to ints yields the
UTF-8 byte range `[from, to)` as a string — the same slice the runtime's
`morph_str_slice` copies. The bounds drop out-of-range bytes harmlessly
(the drop/take discipline). `none` = not a slice step. -/
def sliceStep (env : List (String × Expr)) (e : Expr) : Option Expr :=
  match e with
  | .app (.fvar x) [argS, argF, argT] =>
      if x = "slice" ∧ (env.find? (fun p => p.1 == x)).isNone then
        match eval (ctxOf env) argS, eval (ctxOf env) argF,
              eval (ctxOf env) argT with
        | some (.lit (.string sh)), some (.lit (.int (.ofNat f))),
          some (.lit (.int (.ofNat t))) =>
            let bytes := (strBytesView sh).drop f |>.take (t - f)
            some (.lit (.string (String.fromUTF8!
              (ByteArray.mk ((bytes.map UInt8.ofNat).toArray)))))
        | _, _, _ => none
      else none
  | _ => none

/-- The find builtin's step: an unbound two-actual `find` whose actuals
evaluate to string values yields the byte index of the first occurrence
of the needle in the hay, or -1 when absent — the same search the
runtime's `morph_str_search` runs. `none` = not a find step. -/
def findStep (env : List (String × Expr)) (e : Expr) : Option Expr :=
  match e with
  | .app (.fvar x) [argH, argN] =>
      if x = "find" ∧ (env.find? (fun p => p.1 == x)).isNone then
        match eval (ctxOf env) argH, eval (ctxOf env) argN with
        | some (.lit (.string sh)), some (.lit (.string sn)) =>
            some (.lit (.int (strFindIdx (strBytesView sh) (strBytesView sn))))
        | _, _ => none
      else none
  | _ => none

mutual

/-- Run statements to completion. `acc` carries the most recent expression
statement's value, so the sequence's value is its last expression.
Public (loop 88): the statement preservation theorem in
`Morph.Frontend.HIRInterp` names this runner. -/
def runStmts : Nat → List (String × Expr) → List Stmt → Flow → Ran
  | 0, env, _, _ => (.stuck, env)
  | _ + 1, env, [], acc => (acc, env)
  | fuel + 1, env, .nop :: rest, acc => runStmts fuel env rest acc
  | fuel + 1, env, .exprStmt e :: rest, acc =>
      match printStep env e with
      | some env' => runStmts fuel env' rest acc
      | none =>
          match eval (ctxOf env) e with
          | none => (.stuck, env)
          | some v => runStmts fuel env rest (.value v)
  | fuel + 1, env, .varDecl x _ init :: rest, acc =>
      match readStep env init with
      | some (line, env') =>
          runStmts fuel ((x.name, .lit (.string line)) :: env') rest acc
      | none =>
          match strStep env init with
          | some sv =>
              runStmts fuel ((x.name, .lit (.string sv)) :: env) rest acc
          | none =>
          match concatStep env init with
          | some sv =>
              runStmts fuel ((x.name, .lit (.string sv)) :: env) rest acc
          | none =>
          match lenStep env init with
          | some nv =>
              runStmts fuel ((x.name, nv) :: env) rest acc
          | none =>
          match findStep env init with
          | some nv =>
              runStmts fuel ((x.name, nv) :: env) rest acc
          | none =>
          match sliceStep env init with
          | some sv =>
              runStmts fuel ((x.name, sv) :: env) rest acc
          | none =>
              match eval (ctxOf env) init with
              | none => (.stuck, env)
              | some v => runStmts fuel ((x.name, v) :: env) rest acc
  | fuel + 1, env, .assign x e :: rest, acc =>
      match eval (ctxOf env) e with
      | none => (.stuck, env)
      | some v => runStmts fuel (updateBinding env x.name v) rest acc
  | _fuel + 1, env, .returnStmt e :: _, _ =>
      match eval (ctxOf env) e with
      | none => (.stuck, env)
      | some v => (.returned v, env)
  | _ + 1, env, .break :: _, _acc => (.broke, env)
  | _ + 1, env, .continue :: _, _acc => (.continued, env)
  | fuel + 1, env, .whileLoop cond body :: rest, acc =>
      match runWhile fuel env cond body with
      | (.value u, env') => runStmts fuel env' rest (acc.replace u)
      | (f, env') => (f, env')
  | fuel + 1, env, .doWhile cond body :: rest, acc =>
      match runDoWhile fuel env cond body with
      | (.value u, env') => runStmts fuel env' rest (acc.replace u)
      | (f, env') => (f, env')
  | fuel + 1, env, .ifStmt cond th el :: rest, acc =>
      -- `break`/`continue`/`return` in a branch propagate to the enclosing
      -- loop or function; only a completed branch falls through
      match eval (ctxOf env) cond with
      | some (.lit (.bool true)) =>
        match runStmts fuel env th (.value (.lit .unit)) with
        | (.value u, env') => runStmts fuel env' rest (acc.replace u)
        | (f, env') => (f, env')
      | some (.lit (.bool false)) =>
        match runStmts fuel env el (.value (.lit .unit)) with
        | (.value u, env') => runStmts fuel env' rest (acc.replace u)
        | (f, env') => (f, env')
      | _ => (.stuck, env)
  | fuel + 1, env, .matchStmt scrut arms :: rest, acc =>
      -- loop 78d: first-match-wins over statement arms. Pattern-bound names
      -- (`patVars`) are bound in the arm's environment, positionally from
      -- `matchPat` (the same convention as expression-`match_`); the taken
      -- arm runs like an `if` branch (control effects propagate, a completed
      -- arm falls through). No arm matches: unit, like `match_empty`.
      match eval (ctxOf env) scrut with
      | none => (.stuck, env)
      | some v =>
        match runMatchArms fuel env v arms with
        | (.value u, env') => runStmts fuel env' rest (acc.replace u)
        | (f, env') => (f, env')

/-- `while (cond) body`: one fuel unit per iteration; the body's final
environment is the next iteration's starting environment. `break` exits the
loop as completed; `continue` starts the next iteration; `return` propagates.
The loop's own value is unit. Public (loop 88): named by the statement
preservation theorem. -/
def runWhile (fuel : Nat) (env : List (String × Expr)) (cond : Expr)
    (body : List Stmt) : Ran :=
  match fuel with
  | 0 => (.stuck, env)
  | fuel + 1 =>
    match eval (ctxOf env) cond with
    | some (.lit (.bool true)) =>
      match runStmts fuel env body (.value (.lit .unit)) with
      | (.broke, env') => (.value (.lit .unit), env')
      | (.continued, env') => runWhile fuel env' cond body
      | (.value _, env') => runWhile fuel env' cond body
      | (f, env') => (f, env')
    | some (.lit (.bool false)) => (.value (.lit .unit), env)
    | _ => (.stuck, env)

/-- `do body while (cond)`: the body runs at least once. -/
def runDoWhile (fuel : Nat) (env : List (String × Expr)) (cond : Expr)
    (body : List Stmt) : Ran :=
  match fuel with
  | 0 => (.stuck, env)
  | fuel + 1 =>
    match runStmts fuel env body (.value (.lit .unit)) with
    | (.broke, env') => (.value (.lit .unit), env')
    | (.continued, env') => runWhile fuel env' cond body
    | (.value _, env') =>
        match eval (ctxOf env') cond with
        | some (.lit (.bool true)) => runDoWhile fuel env' cond body
        | some (.lit (.bool false)) => (.value (.lit .unit), env')
        | _ => (.stuck, env')
    | (f, env') => (f, env')

/-- First-match-wins over statement-match arms (loop 78d). `v` is the
scrutinee's evaluated value; a hit runs the arm body in the environment
extended with the pattern's bindings. Fuel-bounded like the other runners:
the body runs at the predecessor fuel, so one unit covers the dispatch. -/
def runMatchArms (fuel : Nat) (env : List (String × Expr)) (v : Expr)
    (arms : List (Pattern × List Stmt)) : Ran :=
  match fuel with
  | 0 => (.stuck, env)
  | fuel + 1 =>
    match arms with
    | [] => (.value (.lit .unit), env)
    | (pat, body) :: rest =>
      match matchPat pat v with
      | some vs =>
        runStmts fuel ((patVars pat).zip vs ++ env) body (.value (.lit .unit))
      | none => runMatchArms fuel env v rest

end

/-! ## `doWhile` characterization (loop 115, supporting HARD-GATES.md G-6)

The body runs before the condition is ever consulted. These pins make the
exact at-least-once discipline machine-checked: the naive desugars
(`body; while cond body`, `while (flag || cond) ...` under strict `or`)
are unfaithful precisely where these lemmas bite — stuck bodies ignore
`cond` entirely, and `break`/`continue` in the first copy behave
 differently than in a leading-copy desugar. -/

/-- `doWhile` at zero fuel is stuck, like every other statement runner. -/
theorem runDoWhile_zero (env : List (String × Expr)) (cond : Expr)
    (body : List Stmt) : runDoWhile 0 env cond body = (.stuck, env) := rfl

/-- A stuck body propagates without consulting `cond` (even a stuck `cond`). -/
theorem runDoWhile_body_stuck (fuel : Nat) (env env' : List (String × Expr))
    (cond : Expr) (body : List Stmt)
    (h : runStmts fuel env body (.value (.lit .unit)) = (.stuck, env')) :
    runDoWhile (fuel + 1) env cond body = (.stuck, env') := by
  simp only [runDoWhile, h]

/-- `break` in the body completes the loop with unit. -/
theorem runDoWhile_body_broke (fuel : Nat) (env env' : List (String × Expr))
    (cond : Expr) (body : List Stmt)
    (h : runStmts fuel env body (.value (.lit .unit)) = (.broke, env')) :
    runDoWhile (fuel + 1) env cond body = (.value (.lit .unit), env') := by
  simp only [runDoWhile, h]

/-- `continue` in the body goes to the condition check (`runWhile`). -/
theorem runDoWhile_body_continued (fuel : Nat)
    (env env' : List (String × Expr)) (cond : Expr) (body : List Stmt)
    (h : runStmts fuel env body (.value (.lit .unit)) = (.continued, env')) :
    runDoWhile (fuel + 1) env cond body = runWhile fuel env' cond body := by
  simp only [runDoWhile, h]

/-- A completed body with a false condition exits with unit. -/
theorem runDoWhile_body_done_false (fuel : Nat)
    (env env' : List (String × Expr)) (cond : Expr) (body : List Stmt)
    (u : Expr)
    (h : runStmts fuel env body (.value (.lit .unit)) = (.value u, env'))
    (hc : eval (ctxOf env') cond = some (.lit (.bool false))) :
    runDoWhile (fuel + 1) env cond body = (.value (.lit .unit), env') := by
  simp only [runDoWhile, h, hc]

/-- A completed body with a true condition iterates. -/
theorem runDoWhile_body_done_true (fuel : Nat)
    (env env' : List (String × Expr)) (cond : Expr) (body : List Stmt)
    (u : Expr)
    (h : runStmts fuel env body (.value (.lit .unit)) = (.value u, env'))
    (hc : eval (ctxOf env') cond = some (.lit (.bool true))) :
    runDoWhile (fuel + 1) env cond body =
      runDoWhile fuel env' cond body := by
  simp only [runDoWhile, h, hc]

/-- Run a whole program: 1024 statement-level fuel units (one per statement,
per `while` iteration), empty starting environment. -/
def runProgram (prog : Program) : Flow :=
  (runStmts 1024 [] prog.stmts (.value (.lit .unit))).1

end Morph.Interp
