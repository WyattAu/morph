/- Copyright 2024-2025 The Morph Project Authors
SPDX-License-Identifier: Apache-2.0
-/
import Morph.Proofs.Branch.Oracle.Membership

/-! ## ArmLookup (split from `Oracle`) -/

namespace Morph.HIRToMIRCorrect

open Morph.Core
open Morph.HIRToMIR
open Morph.MIR
open Morph.Frontend.HIREval
open Morph.Frontend.HIRInterp

-- Per-constructor cases of `runHIRStmts_loopBody_lookup` (spine L2).
--
-- `LoopStmts` lives in the file's `mutual` block, which the `induction`
-- tactic does not support (see `LoopStmts_to_BranchStmts`), so the L2
-- preservation proof is factored: one flat helper per constructor proved
-- below, plus a dispatcher (induction on the statement list, `cases` on the
-- derivation) after the last helper. Each helper takes the tail induction
-- hypothesis `ih` explicitly where its constructor has a `LoopStmts` tail.
/-- Arms never rebind: `ArmStmts` has no `assign`/`varDecl`, and expression
statements, conditions and returns only evaluate. The loop-body HIR
preservation cites this for both arms of every `if`. -/
theorem runHIRStmts_arm_lookup (budget : Nat) {ss : List HIR.Stmt}
    (hss : ArmStmts budget ss) :
    ∀ (fuel : Nat) (henv henv' : HEnv) (acc out : HFlow) (id : HIR.Id),
      runHIRStmts fuel henv ss acc = (out, henv') →
      lookupHEnv henv' id = lookupHEnv henv id := by
  induction hss with
  | nil =>
      intro fuel henv henv' acc out id hrun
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
      intro fuel henv henv' acc out id hrun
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
              exact ih _ _ _ _ _ _ hrun
  | nop rest hrs ih =>
      intro fuel henv henv' acc out id hrun
      cases fuel with
      | zero =>
          rw [runHIRStmts_zero] at hrun
          cases hrun
          rfl
      | succ fh =>
          simp only [runHIRStmts] at hrun
          exact ih _ _ _ _ _ _ hrun
  | ifStmt c th el rest hstr _ hath hael hrs iht ihe ihr =>
      intro fuel henv henv' acc out id hrun
      cases fuel with
      | zero =>
          rw [runHIRStmts_zero] at hrun
          cases hrun
          rfl
      | succ fh =>
          simp only [runHIRStmts] at hrun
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
                        have h1 := iht _ _ _ _ _ id har
                        have h2 := ihr _ _ _ _ _ id hrun
                        rw [h2, h1]
                    | broke =>
                        simp only [] at hrun
                        cases hrun
                        exact iht _ _ _ _ _ id har
                    | continued =>
                        simp only [] at hrun
                        cases hrun
                        exact iht _ _ _ _ _ id har
                    | returned e =>
                        simp only [] at hrun
                        cases hrun
                        exact iht _ _ _ _ _ id har
                    | stuck =>
                        simp only [] at hrun
                        cases hrun
                        exact iht _ _ _ _ _ id har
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
                        have h1 := ihe _ _ _ _ _ id har
                        have h2 := ihr _ _ _ _ _ id hrun
                        rw [h2, h1]
                    | broke =>
                        simp only [] at hrun
                        cases hrun
                        exact ihe _ _ _ _ _ id har
                    | continued =>
                        simp only [] at hrun
                        cases hrun
                        exact ihe _ _ _ _ _ id har
                    | returned e =>
                        simp only [] at hrun
                        cases hrun
                        exact ihe _ _ _ _ _ id har
                    | stuck =>
                        simp only [] at hrun
                        cases hrun
                        exact ihe _ _ _ _ _ id har
              · cases hrun
                rfl
  | returnStmt e rest hstr _ =>
      intro fuel henv henv' acc out id hrun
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
      intro fuel henv henv' acc out id hrun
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
      intro fuel henv henv' acc out id hrun
      cases fuel with
      | zero =>
          rw [runHIRStmts_zero] at hrun
          cases hrun
          rfl
      | succ fh =>
          simp only [runHIRStmts] at hrun
          cases hrun
          rfl

-- Closed straight expressions evaluate to literals, and so does every element
-- of a successful closed-straight block evaluation. Mutual: the `block` case
-- delegates to the list half, whose cons case delegates back.
mutual
/-- A closed straight expression evaluates to a literal. -/
theorem evalHIR_straight_varfree_lit (e : HIR.Expr) :
    VarFree e → IsStraight e →
    ∀ (fuel : Nat) (henv : HEnv) (v : HIR.Expr),
      evalHIR fuel henv e = some v → ∃ w, v = .lit w := by
  intro hvf hstr fuel henv v h
  cases fuel with
  | zero => simp [evalHIR] at h
  | succ fuel =>
      cases e with
      | var id => cases hvf
      | lit val =>
          simp [evalHIR] at h
          exact ⟨_, h.symm⟩
      | unop op e =>
          cases hvf with
          | unop _ _ hv =>
          cases hstr with
          | unop _ _ _ hs =>
          simp only [evalHIR] at h
          obtain ⟨v', heval, hmatch⟩ := bind_some_eq h
          obtain ⟨w', heval'⟩ := evalHIR_straight_varfree_lit e hv hs fuel henv v' heval
          subst heval'
          simp only at hmatch
          cases hr : Executable.evalUnop op (.lit w') with
          | none => simp [hr] at hmatch
          | some w'' =>
              simp [hr] at hmatch
              cases w'' with
              | lit w =>
                  obtain rfl := Option.some.inj hmatch
                  exact ⟨w, rfl⟩
              | _ => simp at hmatch
      | binop op a b =>
          cases hvf with
          | binop _ _ _ hva hvb =>
          cases hstr with
          | binop _ _ _ _ ha hb =>
          simp only [evalHIR] at h
          obtain ⟨va, hevala, hrest⟩ := bind_some_eq h
          obtain ⟨vb, hevalb, hmatch⟩ := bind_some_eq hrest
          obtain ⟨wa, hevala'⟩ := evalHIR_straight_varfree_lit a hva ha fuel henv va hevala
          obtain ⟨wb, hevalb'⟩ := evalHIR_straight_varfree_lit b hvb hb fuel henv vb hevalb
          subst hevala'
          subst hevalb'
          simp only at hmatch
          cases hr : Executable.evalBinop op (.lit wa) (.lit wb) with
          | none => simp [hr] at hmatch
          | some w'' =>
              simp [hr] at hmatch
              cases w'' with
              | lit w =>
                  obtain rfl := Option.some.inj hmatch
                  exact ⟨w, rfl⟩
              | _ => simp at hmatch
      | app fid args => cases hstr
      | lam params body => cases hstr
      | «let» id init body =>
          cases hvf with
          | let_ _ _ _ hvInit hvBody =>
          cases hstr with
          | let_ _ _ _ hsInit hsBody =>
          simp only [evalHIR] at h
          obtain ⟨vi, hevali, hbody⟩ := bind_some_eq h
          obtain ⟨wi, hevali'⟩ := evalHIR_straight_varfree_lit init hvInit hsInit fuel henv vi hevali
          subst hevali'
          exact evalHIR_straight_varfree_lit body hvBody hsBody fuel ((id, .lit wi) :: henv) v hbody
      | ifThenElse c t f => cases hstr
      | whileLoop c body => cases hstr
      | «match» scrut arms => cases hstr
      | block es =>
          cases hvf with
          | block _ hallv =>
          cases hstr with
          | block _ halls =>
          simp only [evalHIR] at h
          obtain ⟨vs, hmap, hmatch⟩ := bind_some_eq h
          have hlit := evalHIR_list_lit es hallv halls fuel henv vs hmap
          cases hvs : vs with
          | nil =>
              simp [hvs] at hmatch
              subst hmatch
              exact ⟨.unit, rfl⟩
          | cons v0 vr =>
              simp only [hvs] at hmatch
              have hne : (v0 :: vr) ≠ [] := by simp
              have hlast : (v0 :: vr).getLast? = some ((v0 :: vr).getLast hne) :=
                List.getLast?_eq_some_getLast hne
              have hgi : (v0 :: vr).getLast! = (v0 :: vr).getLast hne := by
                simp only [List.getLast!_eq_getLast?_getD, hlast, Option.getD_some]
              rw [hgi] at hmatch
              obtain rfl := Option.some.inj hmatch
              rw [hvs] at hlit
              exact hlit _ (List.getLast_mem hne)
      | infer => cases hstr

/-- Every element of a successful closed-straight block evaluation is a literal. -/
theorem evalHIR_list_lit (es : List HIR.Expr) :
    (∀ x ∈ es, VarFree x) → (∀ x ∈ es, IsStraight x) →
    ∀ (fuel : Nat) (henv : HEnv) (vs : List HIR.Expr),
      es.mapM (evalHIR fuel henv) = some vs →
      ∀ v ∈ vs, ∃ w, v = .lit w := by
  intro hallv halls fuel henv vs h v hmem
  cases es with
  | nil =>
      cases vs with
      | nil => simp at hmem
      | cons v0 vr => simp at h
  | cons e0 er =>
      have h0v : VarFree e0 := hallv _ (List.mem_cons_self ..)
      have h0s : IsStraight e0 := halls _ (List.mem_cons_self ..)
      have hrv : ∀ x ∈ er, VarFree x :=
        fun x hx => hallv x (List.mem_cons_of_mem _ hx)
      have hrs : ∀ x ∈ er, IsStraight x :=
        fun x hx => halls x (List.mem_cons_of_mem _ hx)
      obtain ⟨v0, vr, he0, htail, hvs⟩ := mapM_cons_destr h
      subst hvs
      simp only [List.mem_cons] at hmem
      rcases hmem with rfl | hmem
      · exact evalHIR_straight_varfree_lit e0 h0v h0s fuel henv v he0
      · exact evalHIR_list_lit er hrv hrs fuel henv vr htail v hmem
end

/- `boundIds` lives in `Morph.Proofs.Branch.Merge` (L0 proof-crate leaf). -/


end Morph.HIRToMIRCorrect
