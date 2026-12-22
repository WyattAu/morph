/- Copyright 2024-2025 The Morph Project Authors
SPDX-License-Identifier: Apache-2.0
-/
import Morph.Proofs.Branch.Fragments.NoBreakRun

/-! ## Stage C does not shrink Stage A (split from `Fragments`) -/

namespace Morph.HIRToMIRCorrect

open Morph.Core
open Morph.HIRToMIR
open Morph.MIR
open Morph.Frontend.HIREval
open Morph.Frontend.HIRInterp

/-- Every straight-line program is a Stage C program: the new fragment is a
superset, so C3's theorem covers Stage A's programs rather than replacing them. -/
theorem straightStmts_to_branch {budget : Nat} :
    ∀ {ss : List HIR.Stmt}, StraightStmts budget ss → BranchStmts budget ss
  | _, .nil => .nil
  | _, .exprStmt e rest h1 h2 h3 =>
      .cons (.exprStmt e h1 h2) (straightStmts_to_branch h3)
  | _, .varDecl id τ init rest h1 h2 h3 =>
      .cons (.varDecl id τ init h1 h2) (straightStmts_to_branch h3)
  | _, .assign id e rest h1 h2 h3 =>
      .cons (.assign id e h1 h2) (straightStmts_to_branch h3)
  | _, .returnStmt e rest h1 h2 => .returnStmt e rest h1 h2
  | _, .nop rest h => .cons .nop (straightStmts_to_branch h)/-- Loop bodies embed in the branch fragment: every `LoopStmts` constructor maps
to its `BranchStep`/`BranchStmts` counterpart (`break`/`continue` are
constructors on both sides; there is no `while` to map). Structural recursion:
`LoopStmts` lives in the `mutual` block, which the `induction` tactic does not
support. -/
theorem LoopStmts_to_BranchStmts {budget : Nat} :
    ∀ {ss : List HIR.Stmt}, LoopStmts budget ss → BranchStmts budget ss
  | _, .nil => .nil
  | _, .exprStmt e rest h1 h2 h3 =>
      .cons (.exprStmt e h1 h2) (LoopStmts_to_BranchStmts h3)
  | _, .varDecl id τ init rest h1 h2 h3 _ =>
      .cons (.varDecl id τ init h1 h2) (LoopStmts_to_BranchStmts h3)
  | _, .assign id e rest h1 h2 h3 _ =>
      .cons (.assign id e h1 h2) (LoopStmts_to_BranchStmts h3)
  | _, .nop rest h => .cons .nop (LoopStmts_to_BranchStmts h)
  | _, .ifStmt c th el rest h1 h2 hath hael h _ _ =>
      .cons (.ifStmt c th el h1 h2 hath hael) (LoopStmts_to_BranchStmts h)
  | _, .ifStmtBreak c th el rest h1 h2 hath hael h _ =>
      .cons (.ifStmt c th el h1 h2 hath hael)
        (LoopStmts_to_BranchStmts h)
  | _, .returnStmt e rest h1 h2 => .returnStmt e rest h1 h2
  | _, .breakStmt rest h => .cons .breakStmt (LoopStmts_to_BranchStmts h)
  | _, .continueStmt rest h => .cons .continueStmt (LoopStmts_to_BranchStmts h)


end Morph.HIRToMIRCorrect
