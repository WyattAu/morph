/- Copyright 2024-2025 The Morph Project Authors
SPDX-License-Identifier: Apache-2.0
-/

import Morph.HIRToMIRCore
import Morph.HIRToMIRTotal
import Morph.Proofs.Branch.Merge
import Morph.Proofs.Branch.Fragments
import Morph.Proofs.Branch.Fuel
import Morph.Proofs.Branch.LoopAlloc
import Morph.Proofs.Branch.Assembly
import Morph.Proofs.Branch.Equations
import Morph.HIRToMIRLower

/-!
# Stage C infrastructure: growth, freshness, and executor equations

First proof leaf out of the `HIRToMIRBranch` monolith: the C3 groundwork
the arm/loop workers all cite — `lowerStmtsCFG_arm_rho`, the `_inv` /
`_fresh` families, `BranchStep`/`BranchStmts`/`ArmStmts` inversions,
`execBlockFromIn` / `execInstrsFullFromIn` equations, the merge/join
executors, and the assembly helpers (`if_assembly_exit`, `getLast?_mem`,
`arrNe_restExit`). Moved verbatim; the monolith imports this back.
Later workers (`lowerStmtsCFG_arm_total` onward) stay in the monolith
until their own layer is cut.
-/

namespace Morph.HIRToMIRCorrect

open Morph.Core
open Morph.HIRToMIR
open Morph.MIR
open Morph.Frontend.HIREval
open Morph.Frontend.HIRInterp

/-! ## C3 infrastructure: the lowering only grows, and block ids are unique

Loop 174. C3's induction runs the lowered blocks, so it needs three facts
about `lowerStmtsCFG`: supply and block ids only grow, every produced block
id lies in `[nextB, L.next)`, and the produced id sets are duplicate-free.
The induction is on the fragment predicates (`BranchStmts`/`ArmStmts`), not
on the statement list — an `if`'s arms are not structural subterms of the
list, but they are subterms of the predicate proof, and `ArmStmts` having no
`varDecl`/`assign` constructor is what discharges the lowering's arm refusal
without an extra contradiction case. -/

/- Block-assembly lemmas (`nodup_concat`, `findBlock_of_nodup_mem`,
`if_assembly_nodup`, `while_assembly_nodup`, `if_asm_mem_*`) live in
`Morph.Proofs.Branch.Assembly` (L0 proof crate: `Core`/`Total` only).
This module imports it back. -/




/-- Arm lowering never rebinds: for `ArmStmts` (no `varDecl`/`assign`
constructors) `ρ` flows through unchanged. Phase B accepts binds in
top-level arms, but those programs have no `ArmStmts` derivation, so this
still holds as stated — and the C3 workers cite it to discharge the merge
(`mergeIds ρ lt.ρ le.ρ = []`) on the old join path. The worker needs it to
transport the arm's `RelEnv` into the rest segment. -/
theorem lowerStmtsCFG_arm_rho (budget : Nat) :
    ∀ (bId : MIR.BlockId) (cont : Option MIR.BlockId) (ρ : List (HIR.Id × ValId))
      (supply nextB : Nat) (lastVal : ValId) (hasVal : Bool)
      (loop : Option LoopInfo)
      (ss : List HIR.Stmt) (L : Lowered),
      lowerStmtsCFG bId cont true ρ supply nextB lastVal hasVal loop ss = some L →
      ArmStmts budget ss →
      L.ρ = ρ := by
  intro bId cont ρ supply nextB lastVal hasVal loop ss L h hss
  induction hss generalizing bId cont ρ supply nextB lastVal hasVal loop L with
  | nil =>
      simp only [lowerStmtsCFG.eq_def] at h
      cases hv : hasVal with
      | true =>
          simp only [hv] at h
          obtain rfl := Option.some.inj h
          rfl
      | false =>
          simp only [hv] at h
          obtain rfl := Option.some.inj h
          rfl
  | exprStmt e rest hstr _ hrs ih =>
      simp only [lowerStmtsCFG] at h
      cases he : lowerExpr ρ supply e with
      | none => rw [he] at h; simp at h
      | some p =>
          obtain ⟨v0, ie, s1⟩ := p
          rw [he] at h
          simp only [] at h
          cases hr : lowerStmtsCFG bId cont true ρ s1 nextB v0 true loop rest with
          | none => rw [hr] at h; simp at h
          | some q =>
              rw [hr] at h
              simp only [] at h
              obtain rfl := Option.some.inj h
              show q.ρ = ρ
              exact ih _ _ _ _ _ _ _ _ _ hr
  | nop rest hrs ih =>
      simp only [lowerStmtsCFG] at h
      cases hr : lowerStmtsCFG bId cont true ρ supply nextB lastVal
          hasVal loop rest with
      | none => rw [hr] at h; simp at h
      | some q =>
          rw [hr] at h
          obtain rfl := Option.some.inj h
          show q.ρ = ρ
          exact ih _ _ _ _ _ _ _ _ _ hr
  | ifStmt c th el rest hstr _ hath hael hrs iht ihe ihr =>
      simp only [lowerStmtsCFG] at h
      cases heC : lowerExpr ρ supply c with
      | none => rw [heC] at h; simp at h
      | some p =>
          obtain ⟨vc, ic, s1⟩ := p
          rw [heC] at h
          simp only [] at h
          cases ht : lowerStmtsCFG nextB (some (nextB + 2)) true ρ s1
              (nextB + 3) lastVal false loop th with
          | none => rw [ht] at h; simp at h
          | some lt =>
              rw [ht] at h
              simp only [] at h
              cases he : lowerStmtsCFG (nextB + 1) (some (nextB + 2)) true ρ
                  lt.supply lt.next lastVal false loop el with
              | none => rw [he] at h; simp at h
              | some le =>
                  rw [he] at h
                  simp only [] at h
                  -- Phase B: binding-free arms have an empty merge set.
                  have hltρ : lt.ρ = ρ := iht _ _ _ _ _ _ _ _ _ ht
                  have hleρ : le.ρ = ρ := ihe _ _ _ _ _ _ _ _ _ he
                  have hm : mergeIds ρ lt.ρ le.ρ = [] := by
                    rw [hltρ, hleρ]
                    exact mergeIds_self ρ
                  rw [hm] at h
                  simp only [] at h
                  cases hr : lowerStmtsCFG (nextB + 2) cont true ρ
                      (le.supply + 1) le.next le.supply true loop rest with
                  | none => rw [hr] at h; simp at h
                  | some lr =>
                      rw [hr] at h
                      simp only [] at h
                      obtain rfl := Option.some.inj h
                      show lr.ρ = ρ
                      exact ihr _ _ _ _ _ _ _ _ _ hr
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
      | none => simp [hlo] at h
      | some info =>
          simp only [lowerStmtsCFG, hlo] at h
          cases hc : carryCopies ρ info.carried with
          | none => rw [hc] at h; simp at h
          | some copies =>
              rw [hc] at h
              obtain rfl := Option.some.inj h
              rfl
  | continueStmt rest _ =>
      cases hlo : loop with
      | none => simp [hlo] at h
      | some info =>
          simp only [lowerStmtsCFG, hlo] at h
          cases hc : carryCopies ρ info.carried with
          | none => rw [hc] at h; simp at h
          | some copies =>
              rw [hc] at h
              obtain rfl := Option.some.inj h
              rfl
theorem lowerStmtsCFG_arm_inv (budget : Nat) :
    ∀ (bId : MIR.BlockId) (cont : Option MIR.BlockId) (ρ : List (HIR.Id × ValId))
      (supply nextB : Nat) (lastVal : ValId) (hasVal : Bool)
      (loop : Option LoopInfo)
      (ss : List HIR.Stmt) (L : Lowered),
      lowerStmtsCFG bId cont true ρ supply nextB lastVal hasVal loop ss = some L →
      ArmStmts budget ss →
      nextB ≤ L.next ∧ supply ≤ L.supply ∧
        (∀ b ∈ L.blocks, nextB ≤ b.id ∧ b.id < L.next) ∧
        (L.blocks.map Block.id).Nodup := by
  intro bId cont ρ supply nextB lastVal hasVal loop ss L h hss
  induction hss generalizing bId cont ρ supply nextB lastVal hasVal loop L with
  | nil =>
      simp only [lowerStmtsCFG.eq_def] at h
      cases hv : hasVal with
      | true =>
          simp only [hv] at h
          simp at h
          subst h
          exact ⟨Nat.le_refl _, Nat.le_refl _, fun b hb => by simp at hb,
            List.nodup_nil⟩
      | false =>
          simp only [hv] at h
          simp at h
          subst h
          -- The valueless arm emits `const unit` into a fresh register.
          exact ⟨Nat.le_refl _, Nat.le_succ _, fun b hb => by simp at hb,
            List.nodup_nil⟩
  | exprStmt e rest hstr _ hrs ih =>
      simp at h
      cases he : lowerExpr ρ supply e with
      | none => rw [he] at h; simp at h
      | some p =>
          obtain ⟨v0, ie, s1⟩ := p
          rw [he] at h
          simp at h
          cases hr : lowerStmtsCFG bId cont true ρ s1 nextB v0 true loop rest with
          | none => rw [hr] at h; simp at h
          | some q =>
              rw [hr] at h
              simp at h
              subst h
              have hs1 : supply ≤ s1 := lower_mono.1 _ _ _ _ _ _ he
              obtain ⟨hmn, hms, hbnd, hnod⟩ := ih _ _ _ _ _ _ _ _ _ hr
              exact ⟨hmn, Nat.le_trans hs1 hms, hbnd, hnod⟩
  | nop rest hrs ih =>
      simp at h
      cases hr : lowerStmtsCFG bId cont true ρ supply nextB lastVal hasVal loop rest with
      | none => rw [hr] at h; simp at h          | some q =>
              rw [hr] at h
              simp at h
              subst h
              obtain ⟨hmn, hms, hbnd, hnod⟩ := ih _ _ _ _ _ _ _ _ _ hr
              exact ⟨hmn, hms, hbnd, hnod⟩
  | ifStmt c th el rest hstr _ hath hael hrs iht ihe ihr =>
      simp only [lowerStmtsCFG] at h
      cases heC : lowerExpr ρ supply c with
      | none => rw [heC] at h; simp at h
      | some p =>
          obtain ⟨vc, ic, s1⟩ := p
          rw [heC] at h
          simp only [] at h
          cases ht : lowerStmtsCFG nextB (some (nextB + 2)) true ρ s1
              (nextB + 3) lastVal false loop th with
          | none => rw [ht] at h; simp at h
          | some lt =>
              rw [ht] at h
              simp only [] at h
              cases he : lowerStmtsCFG (nextB + 1) (some (nextB + 2)) true ρ
                  lt.supply lt.next lastVal false loop el with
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
                  cases hr : lowerStmtsCFG (nextB + 2) cont true ρ
                      (le.supply + 1) le.next le.supply true loop rest with
                  | none => rw [hr] at h; simp at h
                  | some lr =>
                      rw [hr] at h
                      simp only [] at h
                      obtain rfl := Option.some.inj h
                      dsimp only at ⊢
                      have hs1 : supply ≤ s1 := lower_mono.1 _ _ _ _ _ _ heC
                      obtain ⟨hmnt, hmst, hbndt, hnodt⟩ :=
                        iht _ _ _ _ _ _ _ _ _ ht
                      obtain ⟨hmne, hmse, hbnde, hnode⟩ :=
                        ihe _ _ _ _ _ _ _ _ _ he
                      obtain ⟨hmnr, hmsr, hbndr, hnodr⟩ :=
                        ihr _ _ _ _ _ _ _ _ _ hr
                      refine ⟨by omega, by omega, ?_, ?_⟩
                      · intro b hb
                        simp only [List.mem_append, List.mem_singleton] at hb
                        rcases hb with (((((hb | rfl) | hb) | rfl) | rfl) | hb)
                        · obtain ⟨hlo, hhi⟩ := hbndt b hb
                          exact ⟨Nat.le_trans (Nat.le_add_right _ _) hlo,
                            Nat.lt_of_lt_of_le hhi (Nat.le_trans hmne
                              (Nat.le_trans hmnr (Nat.le_succ _)))⟩
                        · exact ⟨Nat.le_refl _,
                            Nat.lt_of_le_of_lt (Nat.le_trans
                              (Nat.le_trans (Nat.le_trans
                                (Nat.le_add_right _ _) hmnt) hmne) hmnr)
                              (Nat.lt_succ_self _)⟩
                        · obtain ⟨hlo, hhi⟩ := hbnde b hb
                          exact ⟨Nat.le_trans (Nat.le_trans
                              (Nat.le_add_right _ _) hmnt) hlo,
                            Nat.lt_of_lt_of_le hhi (Nat.le_trans hmnr
                              (Nat.le_succ _))⟩
                        · exact ⟨Nat.le_succ _,
                            Nat.lt_of_le_of_lt (Nat.le_trans
                              (Nat.le_trans (Nat.le_trans
                                (Nat.le_trans (Nat.le_succ _)
                                  (Nat.le_succ _)) hmnt) hmne) hmnr)
                              (Nat.lt_succ_self _)⟩
                        · exact ⟨Nat.le_add_right _ _,
                            Nat.lt_of_le_of_lt (Nat.le_trans
                              (Nat.le_trans (Nat.le_trans
                                (Nat.le_succ _) hmnt) hmne) hmnr)
                              (Nat.lt_succ_self _)⟩
                        · obtain ⟨hlo, hhi⟩ := hbndr b hb
                          exact ⟨Nat.le_trans (Nat.le_trans
                              (Nat.le_trans (Nat.le_add_right _ _)
                                hmnt) hmne) hlo,
                            Nat.lt_of_lt_of_le hhi (Nat.le_succ _)⟩
                      · exact if_assembly_nodup (A := lt.blocks)
                          (B := le.blocks) (C := lr.blocks)
                          (thenB := ⟨nextB, lt.instrs, lt.term⟩)
                          (elseB := ⟨nextB + 1, le.instrs, le.term⟩)
                          (joinB := ⟨nextB + 2,
                            [Instr.phi le.supply ((lt.blocks.getLast?.map
                              (fun b => b.id)).getD nextB) lt.val,
                             Instr.phi le.supply ((le.blocks.getLast?.map
                              (fun b => b.id)).getD (nextB + 1)) le.val] ++
                              lr.instrs,
                            lr.term⟩)
                          hmnt hmne hmnr hbndt hbnde hbndr
                          rfl rfl rfl hnodt hnode hnodr
  | returnStmt e rest hstr _ =>
      simp at h
      cases he : lowerExpr ρ supply e with
      | none => rw [he] at h; simp at h
      | some p =>
          obtain ⟨v, ie, s1⟩ := p
          rw [he] at h
          simp at h
          subst h
          have hs1 : supply ≤ s1 := lower_mono.1 _ _ _ _ _ _ he
          exact ⟨Nat.le_refl _, hs1, fun b hb => by simp at hb,
            List.nodup_nil⟩
  | breakStmt rest hrs ih =>
      -- A `break` is terminal (like `return`): under `loop = none` it
      -- refuses, under `some` it snapshots the carried regs then exits.
      cases hlo : loop with
      | none => simp [hlo] at h
      | some info =>
          simp only [lowerStmtsCFG, hlo] at h
          cases hc : carryCopies ρ info.carried with
          | none => simp [hc] at h
          | some copies =>
              simp [hc] at h
              subst h
              exact ⟨Nat.le_refl _, Nat.le_refl _, fun b hb => by simp at hb,
                List.nodup_nil⟩
  | continueStmt rest hrs ih =>
      cases hlo : loop with
      | none => simp [hlo] at h
      | some info =>
          simp only [lowerStmtsCFG, hlo] at h
          cases hc : carryCopies ρ info.carried with
          | none => simp [hc] at h
          | some copies =>
              simp [hc] at h
              subst h
              exact ⟨Nat.le_refl _, Nat.le_refl _, fun b hb => by simp at hb,
                List.nodup_nil⟩


end Morph.HIRToMIRCorrect
