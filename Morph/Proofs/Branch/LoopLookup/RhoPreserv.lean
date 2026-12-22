/- Copyright 2024-2025 The Morph Project Authors
SPDX-License-Identifier: Apache-2.0
-/
import Morph.Proofs.Branch.LoopLookup.CarriedExcl

/-! ## RhoPreserv (split from `LoopLookup`) -/

namespace Morph.HIRToMIRCorrect
open Morph.Core
open Morph.HIRToMIR
open Morph.MIR
open Morph.Frontend.HIREval
open Morph.Frontend.HIRInterp

/- Body preserves lookups for unassigned ids: `assign` only updates its own
id (via `updAssoc`), `exprStmt`/`nop`/`if`/`break`/`continue`/`return` leave
`ρ` unchanged (arms preserve, `varDecl` refused under `loop = some`). By
induction on `LoopStmts`, generalizing the envs. -/
theorem lowerStmtsCFG_loopBody_rho_preserv (budget : Nat) :
    ∀ (bId : MIR.BlockId) (contB : MIR.BlockId) (ρ : List (HIR.Id × ValId))
      (supply nextB : Nat) (lastVal : ValId) (loop : Option LoopInfo)
      (info : LoopInfo)
      (ss : List HIR.Stmt) (L : Lowered) (id : HIR.Id),
      loop = some info →
      lowerStmtsCFG bId (some contB) false ρ supply nextB lastVal true loop ss =
        some L →
      LoopStmts budget ss →
      id ∉ assignedIds ss →
      rhoLookup L.ρ id = rhoLookup ρ id := by
  intro bId contB ρ supply nextB lastVal loop info ss L id hloop h hss hid
  induction ss generalizing bId contB ρ supply nextB lastVal loop info L id with
  | nil =>
      cases hss with
      | nil =>
          simp only [lowerStmtsCFG.eq_def] at h
          obtain rfl := Option.some.inj h
          rfl
  | cons s rest ih =>
      cases hss with
      | exprStmt e rest hstr _ hrs =>
          simp only [lowerStmtsCFG] at h
          cases he : lowerExpr ρ supply e with
          | none => rw [he] at h; simp at h
          | some p =>
              obtain ⟨v0, ie, s1⟩ := p
              rw [he] at h
              simp only [] at h
              cases hr : lowerStmtsCFG bId (some contB) false ρ s1 nextB v0 true loop rest with
              | none => rw [hr] at h; simp at h
              | some q =>
                  rw [hr] at h
                  simp only [] at h
                  obtain rfl := Option.some.inj h
                  show rhoLookup q.ρ id = rhoLookup ρ id
                  have hidR : id ∉ assignedIds rest := by
                    simp only [assignedIds] at hid
                    exact hid
                  exact ih _ _ _ _ _ _ _ _ _ _ hloop hr hrs hidR
      | varDecl vd τ init rest hstr _ hrs _ =>
          cases hlo : loop with
          | none => rw [hloop] at hlo; simp at hlo
          | some inf =>
              simp only [lowerStmtsCFG, hlo] at h
              simp at h
      | assign aid e rest hstr _ hrs _ =>
          simp only [lowerStmtsCFG] at h
          cases he : lowerExpr ρ supply e with
          | none => rw [he] at h; simp at h
          | some p =>
              obtain ⟨v, ie, s1⟩ := p
              rw [he] at h
              simp only [] at h
              cases hr : lowerStmtsCFG bId (some contB) false (updAssoc ρ aid v) s1 nextB lastVal true loop rest with
              | none => rw [hr] at h; simp at h
              | some q =>
                  rw [hr] at h
                  simp only [] at h
                  obtain rfl := Option.some.inj h
                  show rhoLookup q.ρ id = rhoLookup ρ id
                  have hidR : id ∉ assignedIds rest := by
                    simp only [assignedIds] at hid
                    exact fun hm => hid (List.mem_cons_of_mem _ hm)
                  have hne : id ≠ aid := by
                    intro heq
                    apply hid
                    simp only [assignedIds]
                    exact List.mem_cons.mpr (Or.inl heq)
                  have hmid := ih _ _ _ _ _ _ _ _ _ _ hloop hr hrs hidR
                  rw [hmid]
                  exact rhoLookup_updAssoc_ne (fun hh => hne hh.symm) ρ
      | nop rest hrs =>
          simp only [lowerStmtsCFG] at h
          cases hr : lowerStmtsCFG bId (some contB) false ρ supply nextB lastVal true loop rest with
          | none => rw [hr] at h; simp at h
          | some q =>
              rw [hr] at h
              obtain rfl := Option.some.inj h
              show rhoLookup q.ρ id = rhoLookup ρ id
              have hidR : id ∉ assignedIds rest := by
                simp only [assignedIds] at hid
                exact hid
              exact ih _ _ _ _ _ _ _ _ _ _ hloop hr hrs hidR
      | ifStmt c th el rest hstr _ hath hael hrs _ _ =>
          simp only [lowerStmtsCFG] at h
          cases heC : lowerExpr ρ supply c with
          | none => rw [heC] at h; simp at h
          | some p =>
              obtain ⟨vc, ic, s1⟩ := p
              rw [heC] at h
              simp only [] at h
              cases ht : lowerStmtsCFG nextB (some (nextB + 2)) true ρ s1 (nextB + 3) lastVal false loop th with
              | none => rw [ht] at h; simp at h
              | some lt =>
                  rw [ht] at h
                  simp only [] at h
                  cases he : lowerStmtsCFG (nextB + 1) (some (nextB + 2)) true ρ lt.supply lt.next lastVal false loop el with
                  | none => rw [he] at h; simp at h
                  | some le =>
                      rw [he] at h
                      simp only [] at h
                      -- Phase B: binding-free arms have an empty merge set.
                      have hltρ : lt.ρ = ρ :=
                        lowerStmtsCFG_arm_rho budget _ _ _ _ _ _ _ _ _ _ ht hath
                      have hleρ : le.ρ = ρ :=
                        lowerStmtsCFG_arm_rho budget _ _ _ _ _ _ _ _ _ _ he hael
                      have hm : mergeIds ρ lt.ρ le.ρ = [] := by
                        rw [hltρ, hleρ]
                        exact mergeIds_self ρ
                      rw [hm] at h
                      simp only [] at h
                      cases hr : lowerStmtsCFG (nextB + 2) (some contB) false ρ (le.supply + 1) le.next le.supply true loop rest with
                      | none => rw [hr] at h; simp at h
                      | some lr =>
                          rw [hr] at h
                          simp only [] at h
                          obtain rfl := Option.some.inj h
                          show rhoLookup lr.ρ id = rhoLookup ρ id
                          have hidR : id ∉ assignedIds rest := by
                            intro hm
                            apply hid
                            simp only [assignedIds]
                            exact List.mem_append_right
                              (assignedIds th ++ assignedIds el) hm
                          exact ih _ _ _ _ _ _ _ _ _ _ hloop hr hrs hidR
      | ifStmtBreak c th el rest hstr _ hath hael hrs hrest =>
          simp only [lowerStmtsCFG] at h
          cases heC : lowerExpr ρ supply c with
          | none => rw [heC] at h; simp at h
          | some p =>
              obtain ⟨vc, ic, s1⟩ := p
              rw [heC] at h
              simp only [] at h
              cases ht : lowerStmtsCFG nextB (some (nextB + 2)) true ρ s1 (nextB + 3) lastVal false loop th with
              | none => rw [ht] at h; simp at h
              | some lt =>
                  rw [ht] at h
                  simp only [] at h
                  cases he : lowerStmtsCFG (nextB + 1) (some (nextB + 2)) true ρ lt.supply lt.next lastVal false loop el with
                  | none => rw [he] at h; simp at h
                  | some le =>
                      rw [he] at h
                      simp only [] at h
                      -- Phase B: binding-free arms have an empty merge set.
                      have hltρ : lt.ρ = ρ :=
                        lowerStmtsCFG_arm_rho budget _ _ _ _ _ _ _ _ _ _ ht hath
                      have hleρ : le.ρ = ρ :=
                        lowerStmtsCFG_arm_rho budget _ _ _ _ _ _ _ _ _ _ he hael
                      have hm : mergeIds ρ lt.ρ le.ρ = [] := by
                        rw [hltρ, hleρ]
                        exact mergeIds_self ρ
                      rw [hm] at h
                      simp only [] at h
                      cases hr : lowerStmtsCFG (nextB + 2) (some contB) false ρ (le.supply + 1) le.next le.supply true loop rest with
                      | none => rw [hr] at h; simp at h
                      | some lr =>
                          rw [hr] at h
                          simp only [] at h
                          obtain rfl := Option.some.inj h
                          show rhoLookup lr.ρ id = rhoLookup ρ id
                          have hidR : id ∉ assignedIds rest := by
                            intro hm
                            apply hid
                            simp only [assignedIds]
                            exact List.mem_append_right
                              (assignedIds th ++ assignedIds el) hm
                          exact ih _ _ _ _ _ _ _ _ _ _ hloop hr hrs hidR
      | returnStmt e rest hstr _ =>
          simp only [lowerStmtsCFG] at h
          cases he : lowerExpr ρ supply e with
          | none => rw [he] at h; simp at h
          | some p =>
              obtain ⟨v, ie, s1⟩ := p
              rw [he] at h
              simp only [] at h
              obtain rfl := Option.some.inj h
              rfl
      | breakStmt rest _ =>
          cases hlo : loop with
          | none => rw [hloop] at hlo; simp at hlo
          | some inf =>
              simp only [lowerStmtsCFG, hlo] at h
              cases hc : carryCopies ρ inf.carried with
              | none => rw [hc] at h; simp at h
              | some copies =>
                  rw [hc] at h
                  obtain rfl := Option.some.inj h
                  rfl
      | continueStmt rest _ =>
          cases hlo : loop with
          | none => rw [hloop] at hlo; simp at hlo
          | some inf =>
              simp only [lowerStmtsCFG, hlo] at h
              cases hc : carryCopies ρ inf.carried with
              | none => rw [hc] at h; simp at h
              | some copies =>
                  rw [hc] at h
                  obtain rfl := Option.some.inj h
                  rfl

end Morph.HIRToMIRCorrect
