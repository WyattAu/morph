/- Copyright 2024-2025 The Morph Project Authors
SPDX-License-Identifier: Apache-2.0
-/
import Morph.Proofs.Branch.Evidence.Pins

/-! ## Binding arms, nested arms, loops (split from `Evidence`) -/

namespace Morph.HIRToMIRCorrect

open Morph.Core
open Morph.HIRToMIR
open Morph.MIR
open Morph.Frontend.HIREval
open Morph.Frontend.HIRInterp

/-! ## Binding arms: the merge join (C2c evidence)

The merge path (`mergeIds` non-empty) only fires when an id bound *before*
the `if` is rebound inside an arm: the join carries one `mkMergePhis` phi
per rebound id plus the value phi. A fresh `varDecl` inside an arm is not
in the pre-branch env, so it takes the old join verbatim. These pins cover
the merge join: `x` is declared before, assigned in each arm, and read
after. -/

/-- Binding-arm `if`, true edge: `x` is 10 after the join. -/
def bindIfAssignProg : HIR.Program :=
  ⟨[.varDecl ⟨0, "x"⟩ .intType (.lit (.int 0)),
    .ifStmt (.lit (.bool true)) [.assign ⟨0, "x"⟩ (.lit (.int 10))]
      [.assign ⟨0, "x"⟩ (.lit (.int 20))],
    .exprStmt (.var ⟨0, "x"⟩)]⟩

/-- Same program, false edge: `x` is 20 after the join. -/
def bindIfAssignFalseProg : HIR.Program :=
  ⟨[.varDecl ⟨0, "x"⟩ .intType (.lit (.int 0)),
    .ifStmt (.lit (.bool false)) [.assign ⟨0, "x"⟩ (.lit (.int 10))]
      [.assign ⟨0, "x"⟩ (.lit (.int 20))],
    .exprStmt (.var ⟨0, "x"⟩)]⟩

/-- Four blocks, like the binding-free `if`: the merge phi lives in the join. -/
example : (lowerProgramCFG bindIfAssignProg).map (fun f => f.blocks.length) =
    some 4 := by
  native_decide

/-- The bound agrees: entry plus the `if`'s three. -/
example : blockBound 8 bindIfAssignProg.stmts = 4 := by
  native_decide

/-- The true arm's assignment reaches the trailing read. -/
example :
    (lowerProgramCFG bindIfAssignProg).bind
        (fun f => execFuncFrom 4 f ⟨fun _ => none, Store.empty⟩)
      == some (.int 10) := by
  native_decide

/-- The false arm's assignment reaches the trailing read. -/
example :
    (lowerProgramCFG bindIfAssignFalseProg).bind
        (fun f => execFuncFrom 4 f ⟨fun _ => none, Store.empty⟩)
      == some (.int 20) := by
  native_decide


/-! ## Nested arms: the phi's predecessor

The edge into a join comes from the block that actually jumps there. A flat arm
is one block, so that block is the arm's entry; an arm holding a nested `if`
ends in that `if`'s join instead. Naming the arm's entry unconditionally left the
outer phi unfired, so the join returned an unbound register — a lowering bug
found in loop 161 by trying to *encode* the program, not by any test that ran
the flat shape. These two are the regression tests. -/

/-- An `if` in the then-arm: the outer join takes its value from the inner
join's edge, so the outer phi must name that block. -/
def nestedThenProg : HIR.Program :=
  ⟨[.ifStmt (.lit (.bool true))
      [.ifStmt (.lit (.bool false)) [.exprStmt (.lit (.int 7))]
        [.exprStmt (.lit (.int 8))]]
      [.exprStmt (.lit (.int 9))]]⟩

example :
    (lowerProgramCFG nestedThenProg).bind
        (fun f => execFuncFrom 6 f ⟨fun _ => none, Store.empty⟩)
      == some (.int 8) := by
  native_decide

/-- The same shape in the else-arm, so the fix is not specific to one edge. -/
def nestedElseProg : HIR.Program :=
  ⟨[.ifStmt (.lit (.bool false))
      [.exprStmt (.lit (.int 9))]
      [.ifStmt (.lit (.bool true)) [.exprStmt (.lit (.int 7))]
        [.exprStmt (.lit (.int 8))]]]⟩

example :
    (lowerProgramCFG nestedElseProg).bind
        (fun f => execFuncFrom 6 f ⟨fun _ => none, Store.empty⟩)
      == some (.int 7) := by
  native_decide

/-- The bound counts the nested arm, and only the deeper of the two: 1 (entry)
+ 3 (outer `if`) + 3 (inner `if`, in the then-arm). This is the case a flat
"three per statement" bound would get wrong. -/
example : blockBound 8 nestedThenProg.stmts = 7 := by
  native_decide

/-! ## Loops: the header re-reads the carried registers

A loop body that counts (`x = x + 1` while `x < 2`) only terminates because the
header's condition reads the carried register, not the entry value — lowering
the condition in the pre-loop env froze `x` at 0 and spun until fuel ran out
(loop 181). These two pin the fix. -/

/-- Count to two: declare, loop while below two, read back. -/
def whileCountProg : HIR.Program :=
  ⟨[.varDecl ⟨0, "x"⟩ .intType (.lit (.int 0)),
    .whileLoop (.binop .lt (.var ⟨0, "x"⟩) (.lit (.int 2)))
      [.assign ⟨0, "x"⟩ (.binop .add (.var ⟨0, "x"⟩) (.lit (.int 1)))],
    .exprStmt (.var ⟨0, "x"⟩)]⟩

/-- Four blocks: entry, body, header, exit (plus the prologue register). -/
example : (lowerProgramCFG whileCountProg).map (fun f => f.blocks.length) =
    some 4 := by
  native_decide

/-- The bound charges one body traversal per oracle-fuel unit: 1 (entry) +
(2 + 0) * (8 + 1) (the loop) + 0 (the trailing read). -/
example : blockBound 8 whileCountProg.stmts = 19 := by
  native_decide

/-- The counter reaches 2 — and the bound fuel suffices to run it there. -/
example :
    (lowerProgramCFG whileCountProg).bind
        (fun f => execFuncFrom 19 f ⟨fun _ => none, Store.empty⟩)
      == some (.int 2) := by
  native_decide

/-- `break` leaves the loop: an infinite condition still returns. -/
def whileBreakProg : HIR.Program :=
  ⟨[.whileLoop (.lit (.bool true)) [.break],
    .exprStmt (.lit (.int 5))]⟩

example :
    (lowerProgramCFG whileBreakProg).bind
        (fun f => execFuncFrom 5 f ⟨fun _ => none, Store.empty⟩)
      == some (.int 5) := by
  native_decide

/-- End-to-end loop correctness (C7): the `break` program through the program
corollary. This is the first concrete application of the C7 chain — a manual
fragment witness (the body is one `break`, so no `VarFree` obligation), the
oracle run by `rfl` (the loop breaks on its first iteration), and
`lowerProgramCFG_correct` closing it at `blockBound 1024` fuel. -/
example : ∃ f, lowerProgramCFG whileBreakProg = some f ∧
    execFuncFrom (blockBound 1024 whileBreakProg.stmts) f
      ⟨fun _ => none, Store.empty⟩ = some (.int 5) := by
  have hexec : (lowerProgramCFG whileBreakProg).bind
      (fun f => execFuncFrom 5 f ⟨fun _ => none, Store.empty⟩) ==
      some (.int 5) := by
    native_decide
  have hsome : (lowerProgramCFG whileBreakProg).isSome := by
    cases h : lowerProgramCFG whileBreakProg with
    | none => simp [h] at hexec
    | some f => rfl
  obtain ⟨f, hf⟩ := Option.isSome_iff_exists.mp hsome
  refine ⟨f, hf, ?_⟩
  have hfrag : BranchStmts 256 whileBreakProg.stmts :=
    .cons (.whileStmt _ _ (.lit _) (by simp [SLWeight]) (.breakStmt [] .nil))
      (.cons (.exprStmt _ (.lit _) (by simp [SLWeight])) .nil)
  have hrun : runHIRProgram whileBreakProg = .value (.lit (.int 5)) := by
    rfl
  exact lowerProgramCFG_correct 256 whileBreakProg f ⟨[]⟩ hf hfrag (.int 5) hrun


end Morph.HIRToMIRCorrect
