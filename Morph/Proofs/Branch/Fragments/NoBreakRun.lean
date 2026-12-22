/- Copyright 2024-2025 The Morph Project Authors
SPDX-License-Identifier: Apache-2.0
-/
import Morph.Proofs.Branch.Fragments.ArmStmts

/-! ## A no-break run never returns `broke` (split from `Fragments`) -/

namespace Morph.HIRToMIRCorrect

open Morph.Core
open Morph.HIRToMIR
open Morph.MIR
open Morph.Frontend.HIREval
open Morph.Frontend.HIRInterp

theorem ArmNoBreak_run {ss : List HIR.Stmt} (hnb : ArmNoBreak ss) :
    ∀ (fuelH : Nat) (henv henv' : HEnv) (acc out : HFlow),
      acc ≠ .broke →
      runHIRStmts fuelH henv ss acc = (out, henv') →
      out = .broke → False := by
  induction hnb with
  | nil =>
      intro fuelH henv henv' acc out hacc hrun hbroke
      cases fuelH with
      | zero =>
          have hst : out = .stuck := (congrArg Prod.fst hrun).symm
          rw [hst] at hbroke
          exact absurd hbroke (by simp)
      | succ fh =>
          have hacc' : out = acc := (congrArg Prod.fst hrun).symm
          rw [hacc'] at hbroke
          exact absurd hbroke hacc
  | exprStmt e rest _ ih =>
      intro fuelH henv henv' acc out hacc hrun hbroke
      cases fuelH with
      | zero =>
          have hst : out = .stuck := (congrArg Prod.fst hrun).symm
          rw [hst] at hbroke
          exact absurd hbroke (by simp)
      | succ fh =>
          have hstep : runHIRStmts (fh + 1) henv (.exprStmt e :: rest) acc =
              (match evalHIR 256 henv e with
                | none => (HFlow.stuck, henv)
                | some v => runHIRStmts fh henv rest (.value v)) := rfl
          rw [hstep] at hrun
          cases hev : evalHIR 256 henv e with
          | none =>
              rw [hev] at hrun
              have hst : out = .stuck := (congrArg Prod.fst hrun).symm
              rw [hst] at hbroke
              exact absurd hbroke (by simp)
          | some v =>
              rw [hev] at hrun
              exact ih fh henv henv' _ _ (by simp) hrun hbroke
  | nop rest _ ih =>
      intro fuelH henv henv' acc out hacc hrun hbroke
      cases fuelH with
      | zero =>
          have hst : out = .stuck := (congrArg Prod.fst hrun).symm
          rw [hst] at hbroke
          exact absurd hbroke (by simp)
      | succ fh =>
          have hstep : runHIRStmts (fh + 1) henv (.nop :: rest) acc =
              runHIRStmts fh henv rest acc := rfl
          rw [hstep] at hrun
          exact ih fh henv henv' _ _ hacc hrun hbroke
  | ifStmt c th el rest _ _ _ ihth ihel ihrest =>
      intro fuelH henv henv' acc out hacc hrun hbroke
      cases fuelH with
      | zero =>
          have hst : out = .stuck := (congrArg Prod.fst hrun).symm
          rw [hst] at hbroke
          exact absurd hbroke (by simp)
      | succ fh =>
          have hstep : runHIRStmts (fh + 1) henv
              (.ifStmt c th el :: rest) acc =
              (match evalHIR 256 henv c with
                | some (.lit (.bool true)) =>
                    match runHIRStmts fh henv th (.value (.lit .unit)) with
                    | (.value u, env') =>
                        runHIRStmts fh env' rest (acc.replace u)
                    | (f, env') => (f, env')
                | some (.lit (.bool false)) =>
                    match runHIRStmts fh henv el (.value (.lit .unit)) with
                    | (.value u, env') =>
                        runHIRStmts fh env' rest (acc.replace u)
                    | (f, env') => (f, env')
                | _ => (HFlow.stuck, henv)) := rfl
          rw [hstep] at hrun
          cases hev : evalHIR 256 henv c with
          | none =>
              rw [hev] at hrun
              have hst : out = .stuck := (congrArg Prod.fst hrun).symm
              rw [hst] at hbroke
              exact absurd hbroke (by simp)
          | some r =>
              rw [hev] at hrun
              cases r with
              | lit v =>
                  cases v with
                  | bool b =>
                      cases b with
                      | true =>
                          simp only [] at hrun
                          cases har : runHIRStmts fh henv th
                              (.value (.lit .unit)) with
                          | mk out_arm env_arm =>
                              rw [har] at hrun
                              cases out_arm with
                              | value u =>
                                  simp only [] at hrun
                                  exact ihrest fh env_arm henv' _ _
                                    (HFlow_replace_ne_broke _ hacc)
                                    hrun hbroke
                              | returned e =>
                                  have hr : out = .returned e :=
                                    (congrArg Prod.fst hrun).symm
                                  rw [hr] at hbroke
                                  exact absurd hbroke (by simp)
                              | broke =>
                                  exact ihth fh henv env_arm _ _
                                    (by simp) har rfl
                              | continued =>
                                  have hr : out = .continued :=
                                    (congrArg Prod.fst hrun).symm
                                  rw [hr] at hbroke
                                  exact absurd hbroke (by simp)
                              | stuck =>
                                  have hr : out = .stuck :=
                                    (congrArg Prod.fst hrun).symm
                                  rw [hr] at hbroke
                                  exact absurd hbroke (by simp)
                      | false =>
                          simp only [] at hrun
                          cases har : runHIRStmts fh henv el
                              (.value (.lit .unit)) with
                          | mk out_arm env_arm =>
                              rw [har] at hrun
                              cases out_arm with
                              | value u =>
                                  simp only [] at hrun
                                  exact ihrest fh env_arm henv' _ _
                                    (HFlow_replace_ne_broke _ hacc)
                                    hrun hbroke
                              | returned e =>
                                  have hr : out = .returned e :=
                                    (congrArg Prod.fst hrun).symm
                                  rw [hr] at hbroke
                                  exact absurd hbroke (by simp)
                              | broke =>
                                  exact ihel fh henv env_arm _ _
                                    (by simp) har rfl
                              | continued =>
                                  have hr : out = .continued :=
                                    (congrArg Prod.fst hrun).symm
                                  rw [hr] at hbroke
                                  exact absurd hbroke (by simp)
                              | stuck =>
                                  have hr : out = .stuck :=
                                    (congrArg Prod.fst hrun).symm
                                  rw [hr] at hbroke
                                  exact absurd hbroke (by simp)
                  | _ =>
                      have hst : out = .stuck :=
                        (congrArg Prod.fst hrun).symm
                      rw [hst] at hbroke
                      exact absurd hbroke (by simp)
              | _ =>
                  have hst : out = .stuck := (congrArg Prod.fst hrun).symm
                  rw [hst] at hbroke
                  exact absurd hbroke (by simp)
  | returnStmt e rest =>
      intro fuelH henv henv' acc out hacc hrun hbroke
      cases fuelH with
      | zero =>
          have hst : out = .stuck := (congrArg Prod.fst hrun).symm
          rw [hst] at hbroke
          exact absurd hbroke (by simp)
      | succ fh =>
          have hstep : runHIRStmts (fh + 1) henv (.returnStmt e :: rest) acc =
              (match evalHIR 256 henv e with
                | none => (HFlow.stuck, henv)
                | some v => (.returned v, henv)) := rfl
          rw [hstep] at hrun
          cases hev : evalHIR 256 henv e with
          | none =>
              rw [hev] at hrun
              have hst : out = .stuck := (congrArg Prod.fst hrun).symm
              rw [hst] at hbroke
              exact absurd hbroke (by simp)
          | some v =>
              rw [hev] at hrun
              have hr : out = .returned v := (congrArg Prod.fst hrun).symm
              rw [hr] at hbroke
              exact absurd hbroke (by simp)
  | continueStmt rest _ _ih =>
      intro fuelH henv henv' acc out hacc hrun hbroke
      cases fuelH with
      | zero =>
          have hst : out = .stuck := (congrArg Prod.fst hrun).symm
          rw [hst] at hbroke
          exact absurd hbroke (by simp)
      | succ fh =>
          have hstep : runHIRStmts (fh + 1) henv (.continue :: rest) acc =
              (.continued, henv) := rfl
          rw [hstep] at hrun
          have hr : out = .continued := (congrArg Prod.fst hrun).symm
          rw [hr] at hbroke
          exact absurd hbroke (by simp)

/-! `BranchStep` and `BranchStmts` are mutually recursive: an `if`'s arms are
statement lists. (Doc comments inside a `mutual` block break its layout in this
toolchain, hence the section comment here.) -/
mutual

inductive BranchStep (budget : Nat) : HIR.Stmt → Prop where
  | exprStmt (e : HIR.Expr) :
      IsStraight e → SLWeight e < budget → BranchStep budget (.exprStmt e)
  | varDecl (id : HIR.Id) (τ : Typ) (init : HIR.Expr) :
      IsStraight init → SLWeight init < budget → BranchStep budget (.varDecl id τ init)
  | assign (id : HIR.Id) (e : HIR.Expr) :
      IsStraight e → SLWeight e < budget → BranchStep budget (.assign id e)
  | nop : BranchStep budget .nop
  | ifStmt (c : HIR.Expr) (th el : List HIR.Stmt) :
      IsStraight c → SLWeight c < budget →
      ArmStmts budget th → ArmStmts budget el →
      BranchStep budget (.ifStmt c th el)
  | breakStmt : BranchStep budget .break
  | continueStmt : BranchStep budget .continue
  | whileStmt (c : HIR.Expr) (body : List HIR.Stmt) :
      IsStraight c → SLWeight c < budget →
      LoopStmts budget body →
      BranchStep budget (.whileLoop c body)

inductive BranchStmts (budget : Nat) : List HIR.Stmt → Prop where
  | nil : BranchStmts budget []
  | cons {s : HIR.Stmt} {rest : List HIR.Stmt} :
      BranchStep budget s → BranchStmts budget rest → BranchStmts budget (s :: rest)
  | returnStmt (e : HIR.Expr) (rest : List HIR.Stmt) :
      IsStraight e → SLWeight e < budget → BranchStmts budget (.returnStmt e :: rest)

/-- Loop bodies: everything `BranchStmts` allows (bindings included — they
become loop-carried registers) plus `break`/`continue`, but no nested `while`
(the lowering refuses nesting, so there is no constructor for it). Arms of an
`if` inside a body stay `ArmStmts` (arm mode still refuses bindings). -/
inductive LoopStmts (budget : Nat) : List HIR.Stmt → Prop where
  | nil : LoopStmts budget []
  | exprStmt (e : HIR.Expr) (rest : List HIR.Stmt) :
      IsStraight e → SLWeight e < budget → LoopStmts budget rest →
      LoopStmts budget (.exprStmt e :: rest)
  | varDecl (id : HIR.Id) (τ : Typ) (init : HIR.Expr) (rest : List HIR.Stmt) :
      IsStraight init → SLWeight init < budget → LoopStmts budget rest →
      VarFree init →
      LoopStmts budget (.varDecl id τ init :: rest)
  | assign (id : HIR.Id) (e : HIR.Expr) (rest : List HIR.Stmt) :
      IsStraight e → SLWeight e < budget → LoopStmts budget rest →
      VarFree e →
      LoopStmts budget (.assign id e :: rest)
  | nop (rest : List HIR.Stmt) : LoopStmts budget rest → LoopStmts budget (.nop :: rest)
  | ifStmt (c : HIR.Expr) (th el : List HIR.Stmt) (rest : List HIR.Stmt) :
      IsStraight c → SLWeight c < budget →
      ArmStmts budget th → ArmStmts budget el → LoopStmts budget rest →
      ArmNoBreak th → ArmNoBreak el →
      LoopStmts budget (.ifStmt c th el :: rest)
  | ifStmtBreak (c : HIR.Expr) (th el : List HIR.Stmt) (rest : List HIR.Stmt) :
      IsStraight c → SLWeight c < budget →
      ArmStmts budget th → ArmStmts budget el →
      LoopStmts budget rest → ArmStmts budget rest →
      LoopStmts budget (.ifStmt c th el :: rest)
  | returnStmt (e : HIR.Expr) (rest : List HIR.Stmt) :
      IsStraight e → SLWeight e < budget → LoopStmts budget (.returnStmt e :: rest)
  | breakStmt (rest : List HIR.Stmt) :
      LoopStmts budget rest → LoopStmts budget (.break :: rest)
  | continueStmt (rest : List HIR.Stmt) :
      LoopStmts budget rest → LoopStmts budget (.continue :: rest)

end

/-! ## Stage C does not shrink Stage A -/


end Morph.HIRToMIRCorrect
