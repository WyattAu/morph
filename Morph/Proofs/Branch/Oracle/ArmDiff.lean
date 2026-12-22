/- Copyright 2024-2025 The Morph Project Authors
SPDX-License-Identifier: Apache-2.0
-/
import Morph.Proofs.Branch.Oracle.ArmLookup

/-! ## ArmDiff (split from `Oracle`) -/

namespace Morph.HIRToMIRCorrect

open Morph.Core
open Morph.HIRToMIR
open Morph.MIR
open Morph.Frontend.HIREval
open Morph.Frontend.HIRInterp

/-- C2c HIR fact: an arm run preserves every lookup outside its bound set.
Phase B moved the binding-arm induction to `runHIRStmts_bindArm_lookup_diff`
(which the merge proof cites per arm); this stays as the one-line corollary
for the binding-free fragment. `runHIRStmts_arm_lookup` keeps its own
induction rather than deriving from the binding version: `returnStmt` is
terminal in `ArmStmts` with an unconstrained tail, so `boundIds` can be
nonempty while the run still preserves every lookup (terminality, not
binding-freedom) — the side condition would be unprovable there. -/
theorem runHIRStmts_arm_lookup_diff (budget : Nat) {ss : List HIR.Stmt}
    (hss : ArmStmts budget ss) :
    ∀ (fuel : Nat) (henv henv' : HEnv) (acc out : HFlow) (id : HIR.Id),
      runHIRStmts fuel henv ss acc = (out, henv') →
      id ∉ boundIds ss →
      lookupHEnv henv' id = lookupHEnv henv id := by
  intro fuel henv henv' acc out id hrun _hnin
  exact runHIRStmts_arm_lookup budget hss _ _ _ _ _ _ hrun

/-- C2c HIR fact over binding arms: a `BindArmStmts` run preserves every
lookup outside its bound set. This is the per-constructor induction the
merge proof cites to discharge the side condition per arm: `varDecl`
resp. `assign` touch only their own id (via `lookupHEnv_cons_ne` resp.
`lookupHEnv_updateHEnv_ne`), and the `if` case splits the `boundIds`
append across both arms and the rest. -/
theorem runHIRStmts_bindArm_lookup_diff (budget : Nat) {ss : List HIR.Stmt}
    (hss : BindArmStmts budget ss) :
    ∀ (fuel : Nat) (henv henv' : HEnv) (acc out : HFlow) (id : HIR.Id),
      runHIRStmts fuel henv ss acc = (out, henv') →
      id ∉ boundIds ss →
      lookupHEnv henv' id = lookupHEnv henv id := by
  induction hss with
  | nil =>
      intro fuel henv henv' acc out id hrun _hnin
      cases fuel with
      | zero =>
          rw [runHIRStmts_zero] at hrun
          cases hrun
          rfl
      | succ fh =>
          rw [runHIRStmts_nil] at hrun
          cases hrun
          rfl
  | exprStmt e rest hstr _ hrs ih =>
      intro fuel henv henv' acc out id hrun hnin
      cases fuel with
      | zero =>
          rw [runHIRStmts_zero] at hrun
          cases hrun
          rfl
      | succ fh =>
          simp only [runHIRStmts] at hrun
          cases hev : evalHIR 256 henv e with
          | none =>
              rw [hev] at hrun
              simp only [] at hrun
              cases hrun
              rfl
          | some v =>
              rw [hev] at hrun
              simp only [] at hrun
              have hnin_rest : id ∉ boundIds rest := by
                intro hm
                exact hnin (by simp [boundIds, hm])
              exact ih _ _ _ _ _ _ hrun hnin_rest
  | varDecl id' τ init rest hstr _ hrs _ ih =>
      intro fuel henv henv' acc out id hrun hnin
      cases fuel with
      | zero =>
          rw [runHIRStmts_zero] at hrun
          cases hrun
          rfl
      | succ fh =>
          have hstep : runHIRStmts (fh + 1) henv
              (.varDecl id' τ init :: rest) acc =
              (match evalHIR 256 henv init with
                | none => (HFlow.stuck, henv)
                | some v => runHIRStmts fh ((id', v) :: henv) rest acc) := rfl
          rw [hstep] at hrun
          cases hev : evalHIR 256 henv init with
          | none =>
              rw [hev] at hrun
              simp only [] at hrun
              cases hrun
              rfl
          | some v =>
              rw [hev] at hrun
              simp only [] at hrun
              have hne : id ≠ id' := by
                intro heq
                subst heq
                simp [boundIds] at hnin
              have hnin_rest : id ∉ boundIds rest := by
                intro hm
                exact hnin (by simp [boundIds, hm])
              have h1 := ih _ _ _ _ _ _ hrun hnin_rest
              rw [h1]
              exact lookupHEnv_cons_ne (Ne.symm hne)
  | assign id' e rest hstr _ hrs _ ih =>
      intro fuel henv henv' acc out id hrun hnin
      cases fuel with
      | zero =>
          rw [runHIRStmts_zero] at hrun
          cases hrun
          rfl
      | succ fh =>
          have hstep : runHIRStmts (fh + 1) henv
              (.assign id' e :: rest) acc =
              (match evalHIR 256 henv e with
                | none => (HFlow.stuck, henv)
                | some v => runHIRStmts fh (updateHEnv henv id' v) rest acc) :=
            rfl
          rw [hstep] at hrun
          cases hev : evalHIR 256 henv e with
          | none =>
              rw [hev] at hrun
              simp only [] at hrun
              cases hrun
              rfl
          | some v =>
              rw [hev] at hrun
              simp only [] at hrun
              have hne : id ≠ id' := by
                intro heq
                subst heq
                simp [boundIds] at hnin
              have hnin_rest : id ∉ boundIds rest := by
                intro hm
                exact hnin (by simp [boundIds, hm])
              have h1 := ih _ _ _ _ _ _ hrun hnin_rest
              rw [h1]
              exact lookupHEnv_updateHEnv_ne (Ne.symm hne)
  | nop rest hrs ih =>
      intro fuel henv henv' acc out id hrun hnin
      cases fuel with
      | zero =>
          rw [runHIRStmts_zero] at hrun
          cases hrun
          rfl
      | succ fh =>
          simp only [runHIRStmts] at hrun
          have hnin_rest : id ∉ boundIds rest := by
            intro hm
            exact hnin (by simp [boundIds, hm])
          exact ih _ _ _ _ _ _ hrun hnin_rest
  | ifStmt c th el rest hstr _ hath hael hrs ihr =>
      intro fuel henv henv' acc out id hrun hnin
      cases fuel with
      | zero =>
          rw [runHIRStmts_zero] at hrun
          cases hrun
          rfl
      | succ fh =>
          simp only [runHIRStmts] at hrun
          have hnin_all : id ∉ boundIds th ++ boundIds el ++ boundIds rest := by
            simpa [boundIds] using hnin
          simp only [List.mem_append, not_or] at hnin_all
          obtain ⟨⟨hnin_th, hnin_el⟩, hnin_rest⟩ := hnin_all
          cases hev : evalHIR 256 henv c with
          | none =>
              rw [hev] at hrun
              simp only [] at hrun
              cases hrun
              rfl
          | some v =>
              rw [hev] at hrun
              split at hrun
              · rename_i heq
                rw [Option.some.injEq] at heq
                have heq2 : v = HIR.Expr.lit (.bool true) := by
                  simpa using heq
                subst heq2
                cases har : runHIRStmts fh henv th
                    (.value (.lit .unit)) with
                | mk outA envA =>
                    rw [har] at hrun
                    cases outA with
                    | value u =>
                        simp only [] at hrun
                        have h1 := runHIRStmts_arm_lookup_diff budget hath _ _ _ _ _ _ har hnin_th
                        have h2 := ihr _ _ _ _ _ _ hrun hnin_rest
                        rw [h2, h1]
                    | broke =>
                        simp only [] at hrun
                        cases hrun
                        exact runHIRStmts_arm_lookup_diff budget hath _ _ _ _ _ _ har hnin_th
                    | continued =>
                        simp only [] at hrun
                        cases hrun
                        exact runHIRStmts_arm_lookup_diff budget hath _ _ _ _ _ _ har hnin_th
                    | returned e =>
                        simp only [] at hrun
                        cases hrun
                        exact runHIRStmts_arm_lookup_diff budget hath _ _ _ _ _ _ har hnin_th
                    | stuck =>
                        simp only [] at hrun
                        cases hrun
                        exact runHIRStmts_arm_lookup_diff budget hath _ _ _ _ _ _ har hnin_th
              · rename_i heq
                rw [Option.some.injEq] at heq
                have heq2 : v = HIR.Expr.lit (.bool false) := by
                  simpa using heq
                subst heq2
                cases har : runHIRStmts fh henv el
                    (.value (.lit .unit)) with
                | mk outA envA =>
                    rw [har] at hrun
                    cases outA with
                    | value u =>
                        simp only [] at hrun
                        have h1 := runHIRStmts_arm_lookup_diff budget hael _ _ _ _ _ _ har hnin_el
                        have h2 := ihr _ _ _ _ _ _ hrun hnin_rest
                        rw [h2, h1]
                    | broke =>
                        simp only [] at hrun
                        cases hrun
                        exact runHIRStmts_arm_lookup_diff budget hael _ _ _ _ _ _ har hnin_el
                    | continued =>
                        simp only [] at hrun
                        cases hrun
                        exact runHIRStmts_arm_lookup_diff budget hael _ _ _ _ _ _ har hnin_el
                    | returned e =>
                        simp only [] at hrun
                        cases hrun
                        exact runHIRStmts_arm_lookup_diff budget hael _ _ _ _ _ _ har hnin_el
                    | stuck =>
                        simp only [] at hrun
                        cases hrun
                        exact runHIRStmts_arm_lookup_diff budget hael _ _ _ _ _ _ har hnin_el
              · cases hrun
                rfl
  | returnStmt e rest hstr _ =>
      intro fuel henv henv' acc out id hrun _hnin
      cases fuel with
      | zero =>
          rw [runHIRStmts_zero] at hrun
          cases hrun
          rfl
      | succ fh =>
          simp only [runHIRStmts] at hrun
          cases hev : evalHIR 256 henv e with
          | none =>
              rw [hev] at hrun
              simp only [] at hrun
              cases hrun
              rfl
          | some v =>
              rw [hev] at hrun
              simp only [] at hrun
              cases hrun
              rfl
  | breakStmt rest hrs ih =>
      intro fuel henv henv' acc out id hrun _hnin
      cases fuel with
      | zero =>
          rw [runHIRStmts_zero] at hrun
          cases hrun
          rfl
      | succ fh =>
          simp only [runHIRStmts] at hrun
          cases hrun
          rfl
  | continueStmt rest hrs ih =>
      intro fuel henv henv' acc out id hrun _hnin
      cases fuel with
      | zero =>
          rw [runHIRStmts_zero] at hrun
          cases hrun
          rfl
      | succ fh =>
          simp only [runHIRStmts] at hrun
          cases hrun
          rfl


end Morph.HIRToMIRCorrect
