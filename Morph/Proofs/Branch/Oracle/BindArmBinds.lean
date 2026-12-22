/- Copyright 2024-2025 The Morph Project Authors
SPDX-License-Identifier: Apache-2.0
-/
import Morph.Proofs.Branch.Oracle.ArmDiff

/-! ## BindArmBinds (split from `Oracle`) -/

namespace Morph.HIRToMIRCorrect

open Morph.Core
open Morph.HIRToMIR
open Morph.MIR
open Morph.Frontend.HIREval
open Morph.Frontend.HIRInterp

/-- C2c HIR fact over binding arms: a post-run lookup is either a literal
or the pre-run lookup unchanged. `varDecl`/`assign` bind `VarFree` straight
inits (`evalHIR_straight_varfree_lit`), everything else preserves the env;
the `if` case composes the taken-arm disjunction with the rest disjunction,
and terminal outcomes (`return`/`break`/`continue`/stuck) stop in an env the
arm IH already covers. No `boundIds` side condition is needed (the claim is
outcome-agnostic): untaken-arm ids simply take the unchanged right
branch. The future top-level binding-arm `RelEnv` assembly cites this for
arm-post literals: the left branch is a literal, the right branch goes
through the outer branch-point `RelEnv` at an unmerged id. -/
theorem runHIRStmts_bindArm_binds_lit (budget : Nat) {ss : List HIR.Stmt}
    (hss : BindArmStmts budget ss) :
    ∀ (fuel : Nat) (henv henv' : HEnv) (acc out : HFlow) (id : HIR.Id)
      (v : HIR.Expr),
      runHIRStmts fuel henv ss acc = (out, henv') →
      lookupHEnv henv' id = some v →
      (∃ w, v = .lit w) ∨ lookupHEnv henv id = some v := by
  induction hss with
  | nil =>
      intro fuel henv henv' acc out id v hrun hlook
      cases fuel with
      | zero =>
          rw [runHIRStmts_zero] at hrun
          cases hrun
          exact Or.inr hlook
      | succ fh =>
          rw [runHIRStmts_nil] at hrun
          cases hrun
          exact Or.inr hlook
  | exprStmt e rest hstr _ hrs ih =>
      intro fuel henv henv' acc out id v hrun hlook
      cases fuel with
      | zero =>
          rw [runHIRStmts_zero] at hrun
          cases hrun
          exact Or.inr hlook
      | succ fh =>
          simp only [runHIRStmts] at hrun
          cases hev : evalHIR 256 henv e with
          | none =>
              rw [hev] at hrun
              simp only [] at hrun
              cases hrun
              exact Or.inr hlook
          | some ev =>
              rw [hev] at hrun
              simp only [] at hrun
              exact ih _ _ _ _ _ _ _ hrun hlook
  | varDecl id' τ init rest hstr _ hrs hfree ih =>
      intro fuel henv henv' acc out id v hrun hlook
      cases fuel with
      | zero =>
          rw [runHIRStmts_zero] at hrun
          cases hrun
          exact Or.inr hlook
      | succ fh =>
          have hstep : runHIRStmts (fh + 1) henv
              (.varDecl id' τ init :: rest) acc =
              (match evalHIR 256 henv init with
                | none => (HFlow.stuck, henv)
                | some ev => runHIRStmts fh ((id', ev) :: henv) rest acc) := rfl
          rw [hstep] at hrun
          cases hev : evalHIR 256 henv init with
          | none =>
              rw [hev] at hrun
              simp only [] at hrun
              cases hrun
              exact Or.inr hlook
          | some ev =>
              rw [hev] at hrun
              simp only [] at hrun
              have h1 := ih _ _ _ _ _ _ _ hrun hlook
              rcases h1 with h1 | h1
              · exact Or.inl h1
              · by_cases heq : id = id'
                · subst heq
                  rw [lookupHEnv_cons_head] at h1
                  obtain rfl := Option.some.inj h1
                  obtain ⟨w, hw⟩ :=
                    evalHIR_straight_varfree_lit init hfree hstr 256 henv ev hev
                  exact Or.inl ⟨w, hw⟩
                · rw [lookupHEnv_cons_ne (Ne.symm heq)] at h1
                  exact Or.inr h1
  | assign id' e rest hstr _ hrs hfree ih =>
      intro fuel henv henv' acc out id v hrun hlook
      cases fuel with
      | zero =>
          rw [runHIRStmts_zero] at hrun
          cases hrun
          exact Or.inr hlook
      | succ fh =>
          have hstep : runHIRStmts (fh + 1) henv
              (.assign id' e :: rest) acc =
              (match evalHIR 256 henv e with
                | none => (HFlow.stuck, henv)
                | some ev =>
                    runHIRStmts fh (updateHEnv henv id' ev) rest acc) :=
            rfl
          rw [hstep] at hrun
          cases hev : evalHIR 256 henv e with
          | none =>
              rw [hev] at hrun
              simp only [] at hrun
              cases hrun
              exact Or.inr hlook
          | some ev =>
              rw [hev] at hrun
              simp only [] at hrun
              have h1 := ih _ _ _ _ _ _ _ hrun hlook
              rcases h1 with h1 | h1
              · exact Or.inl h1
              · by_cases heq : id = id'
                · subst heq
                  rw [lookupHEnv_updateHEnv_head] at h1
                  cases hpre : lookupHEnv henv id with
                  | none => simp [hpre] at h1
                  | some vpre =>
                      simp only [hpre, Option.map_some, Option.some.injEq] at h1
                      obtain rfl := h1
                      obtain ⟨w, hw⟩ :=
                        evalHIR_straight_varfree_lit e hfree hstr 256 henv ev hev
                      exact Or.inl ⟨w, hw⟩
                · have h2 : lookupHEnv henv id = some v := by
                    have hne : ¬ id' = id := Ne.symm heq
                    rwa [lookupHEnv_updateHEnv_ne hne] at h1
                  exact Or.inr h2
  | nop rest hrs ih =>
      intro fuel henv henv' acc out id v hrun hlook
      cases fuel with
      | zero =>
          rw [runHIRStmts_zero] at hrun
          cases hrun
          exact Or.inr hlook
      | succ fh =>
          simp only [runHIRStmts] at hrun
          exact ih _ _ _ _ _ _ _ hrun hlook
  | ifStmt c th el rest hstr _ hath hael hrs ihr =>
      intro fuel henv henv' acc out id v hrun hlook
      cases fuel with
      | zero =>
          rw [runHIRStmts_zero] at hrun
          cases hrun
          exact Or.inr hlook
      | succ fh =>
          simp only [runHIRStmts] at hrun
          cases hev : evalHIR 256 henv c with
          | none =>
              rw [hev] at hrun
              simp only [] at hrun
              cases hrun
              exact Or.inr hlook
          | some ev =>
              rw [hev] at hrun
              split at hrun
              · rename_i heq
                rw [Option.some.injEq] at heq
                have heq2 : ev = HIR.Expr.lit (.bool true) := by
                  simpa using heq
                subst heq2
                cases har : runHIRStmts fh henv th
                    (.value (.lit .unit)) with
                | mk outA envA =>
                    rw [har] at hrun
                    cases outA with
                    | value u =>
                        simp only [] at hrun
                        have h1 := ihr _ _ _ _ _ _ _ hrun hlook
                        rcases h1 with h1 | h1
                        · exact Or.inl h1
                        · have hpres := runHIRStmts_arm_lookup budget hath _ _ _ _ _ id har
                          rw [hpres] at h1
                          exact Or.inr h1
                    | broke =>
                        simp only [] at hrun
                        cases hrun
                        exact Or.inr ((runHIRStmts_arm_lookup budget hath _ _ _ _ _ id har) ▸ hlook)
                    | continued =>
                        simp only [] at hrun
                        cases hrun
                        exact Or.inr ((runHIRStmts_arm_lookup budget hath _ _ _ _ _ id har) ▸ hlook)
                    | returned e =>
                        simp only [] at hrun
                        cases hrun
                        exact Or.inr ((runHIRStmts_arm_lookup budget hath _ _ _ _ _ id har) ▸ hlook)
                    | stuck =>
                        simp only [] at hrun
                        cases hrun
                        exact Or.inr ((runHIRStmts_arm_lookup budget hath _ _ _ _ _ id har) ▸ hlook)
              · rename_i heq
                rw [Option.some.injEq] at heq
                have heq2 : ev = HIR.Expr.lit (.bool false) := by
                  simpa using heq
                subst heq2
                cases har : runHIRStmts fh henv el
                    (.value (.lit .unit)) with
                | mk outA envA =>
                    rw [har] at hrun
                    cases outA with
                    | value u =>
                        simp only [] at hrun
                        have h1 := ihr _ _ _ _ _ _ _ hrun hlook
                        rcases h1 with h1 | h1
                        · exact Or.inl h1
                        · have hpres := runHIRStmts_arm_lookup budget hael _ _ _ _ _ id har
                          rw [hpres] at h1
                          exact Or.inr h1
                    | broke =>
                        simp only [] at hrun
                        cases hrun
                        exact Or.inr ((runHIRStmts_arm_lookup budget hael _ _ _ _ _ id har) ▸ hlook)
                    | continued =>
                        simp only [] at hrun
                        cases hrun
                        exact Or.inr ((runHIRStmts_arm_lookup budget hael _ _ _ _ _ id har) ▸ hlook)
                    | returned e =>
                        simp only [] at hrun
                        cases hrun
                        exact Or.inr ((runHIRStmts_arm_lookup budget hael _ _ _ _ _ id har) ▸ hlook)
                    | stuck =>
                        simp only [] at hrun
                        cases hrun
                        exact Or.inr ((runHIRStmts_arm_lookup budget hael _ _ _ _ _ id har) ▸ hlook)
              · cases hrun
                exact Or.inr hlook
  | returnStmt e rest hstr _ =>
      intro fuel henv henv' acc out id v hrun hlook
      cases fuel with
      | zero =>
          rw [runHIRStmts_zero] at hrun
          cases hrun
          exact Or.inr hlook
      | succ fh =>
          simp only [runHIRStmts] at hrun
          cases hev : evalHIR 256 henv e with
          | none =>
              rw [hev] at hrun
              simp only [] at hrun
              cases hrun
              exact Or.inr hlook
          | some ev =>
              rw [hev] at hrun
              simp only [] at hrun
              cases hrun
              exact Or.inr hlook
  | breakStmt rest hrs ih =>
      intro fuel henv henv' acc out id v hrun hlook
      cases fuel with
      | zero =>
          rw [runHIRStmts_zero] at hrun
          cases hrun
          exact Or.inr hlook
      | succ fh =>
          simp only [runHIRStmts] at hrun
          cases hrun
          exact Or.inr hlook
  | continueStmt rest hrs ih =>
      intro fuel henv henv' acc out id v hrun hlook
      cases fuel with
      | zero =>
          rw [runHIRStmts_zero] at hrun
          cases hrun
          exact Or.inr hlook
      | succ fh =>
          simp only [runHIRStmts] at hrun
          cases hrun
          exact Or.inr hlook


end Morph.HIRToMIRCorrect
