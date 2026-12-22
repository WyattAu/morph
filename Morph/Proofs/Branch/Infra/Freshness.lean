/- Copyright 2024-2025 The Morph Project Authors
SPDX-License-Identifier: Apache-2.0
-/
import Morph.Proofs.Branch.Infra.LoopBodyInv

/-! ## Freshness (split from `Infra`) -/

namespace Morph.HIRToMIRCorrect

open Morph.Core
open Morph.HIRToMIR
open Morph.MIR
open Morph.Frontend.HIREval
open Morph.Frontend.HIRInterp

/-! ## Freshness is preserved (C7-core, piece 1)

`whileLoop_correct` concludes `FreshAbove lb.ρ (lb.supply + 1)` — the loop
body's exit env mentions only registers below its supply — and all three
`whileLoop_correct` use-sites take that fact from the deferred theorem. These
three lemmas prove it outright, mirroring the `branch_inv`/`arm_inv`/
`loopBody_inv` trio case-for-case (same inductions, same supply-growth facts
from `arm_inv`, only the conclusion changes): arm lowering never rebinds, so
its input freshness suffices; loop bodies and branch programs thread it
through `lowerExpr` (`lower_result_lt`), `varDecl` (fresh head register),
`assign` (`updAssoc_mem`), and the `mkCarried` allocation
(`mkCarried_growth_fresh`). -/
theorem lowerStmtsCFG_arm_fresh (budget : Nat) :
    ∀ (bId : MIR.BlockId) (cont : Option MIR.BlockId) (ρ : List (HIR.Id × ValId))
      (supply nextB : Nat) (lastVal : ValId) (hasVal : Bool)
      (loop : Option LoopInfo)
      (ss : List HIR.Stmt) (L : Lowered),
      lowerStmtsCFG bId cont true ρ supply nextB lastVal hasVal loop ss = some L →
      ArmStmts budget ss →
      FreshAbove ρ supply → lastVal < supply →
      FreshAbove L.ρ L.supply := by
  intro bId cont ρ supply nextB lastVal hasVal loop ss L h hss hfresh hlast
  induction hss generalizing bId cont ρ supply nextB lastVal hasVal loop L with
  | nil =>
      simp only [lowerStmtsCFG.eq_def] at h
      cases hv : hasVal with
      | true =>
          simp only [hv] at h
          simp at h
          subst h
          exact hfresh
      | false =>
          simp only [hv] at h
          simp at h
          subst h
          exact FreshAbove.mono ρ supply (supply + 1) (Nat.le_succ _) hfresh
  | exprStmt e rest hstr _ hrs ih =>
      simp only [lowerStmtsCFG] at h
      cases he : lowerExpr ρ supply e with
      | none => rw [he] at h; simp at h
      | some p =>
          obtain ⟨v, ie, s1⟩ := p
          rw [he] at h
          simp only [] at h
          cases hr : lowerStmtsCFG bId cont true ρ s1 nextB v true loop rest with
          | none => rw [hr] at h; simp at h
          | some q =>
              rw [hr] at h
              simp only [] at h
              have hs1 : supply ≤ s1 := lower_mono.1 _ _ _ _ _ _ he
              have hv : v < s1 := lower_result_lt.1 _ _ _ _ _ _ he hfresh
              have hq := ih _ _ _ _ _ _ _ _ _ hr
                (FreshAbove.mono ρ supply s1 hs1 hfresh) hv
              obtain rfl := Option.some.inj h
              exact hq
  | nop rest hrs ih =>
      simp only [lowerStmtsCFG] at h
      exact ih _ _ _ _ _ _ _ _ _ h hfresh hlast  | ifStmt c th el rest hstr _ hath hael hrs iht ihe ihr =>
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
                      have hs1 : supply ≤ s1 := lower_mono.1 _ _ _ _ _ _ heC
                      have hlt : s1 ≤ lt.supply :=
                        (lowerStmtsCFG_arm_inv budget _ _ _ _ _ _ _ _ _ _ ht
                          hath).2.1
                      have hle : lt.supply ≤ le.supply :=
                        (lowerStmtsCFG_arm_inv budget _ _ _ _ _ _ _ _ _ _ he
                          hael).2.1
                      have hq := ihr _ _ _ _ _ _ _ _ _ hr
                        (FreshAbove.mono ρ supply (le.supply + 1) (by omega)
                          hfresh)
                        (Nat.lt_succ_self _)
                      obtain rfl := Option.some.inj h
                      dsimp only at ⊢
                      exact hq
  | returnStmt e rest hstr _ =>
      simp at h
      cases he : lowerExpr ρ supply e with
      | none => rw [he] at h; simp at h
      | some p =>
          obtain ⟨v, ie, s1⟩ := p
          rw [he] at h
          simp at h
          subst h
          exact FreshAbove.mono ρ supply s1
            (lower_mono.1 _ _ _ _ _ _ he) hfresh
  | breakStmt rest hrs ih =>
      cases hlo : loop with
      | none => simp [hlo] at h
      | some info =>
          simp only [lowerStmtsCFG, hlo] at h
          cases hc : carryCopies ρ info.carried with
          | none => simp [hc] at h
          | some copies =>
              simp [hc] at h
              subst h
              exact hfresh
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
              exact hfresh

/-- Freshness is preserved by loop-body lowering (list induction plus `cases`
inversion, exactly as in `loopBody_inv`; each `if` arm cites `arm_fresh`). -/
theorem lowerStmtsCFG_loopBody_fresh (budget : Nat) :
    ∀ (bId : MIR.BlockId) (cont : Option MIR.BlockId) (ρ : List (HIR.Id × ValId))
      (supply nextB : Nat) (lastVal : ValId) (hasVal : Bool)
      (loop : Option LoopInfo)
      (ss : List HIR.Stmt) (L : Lowered),
      lowerStmtsCFG bId cont false ρ supply nextB lastVal hasVal loop ss = some L →
      LoopStmts budget ss →
      FreshAbove ρ supply → lastVal < supply →
      FreshAbove L.ρ L.supply := by
  intro bId cont ρ supply nextB lastVal hasVal loop ss
  induction ss generalizing bId cont ρ supply nextB lastVal hasVal loop with
  | nil =>
      intro L h hss hfresh hlast
      cases hss with
      | nil =>
          simp only [lowerStmtsCFG.eq_def] at h
          simp at h
          subst h
          exact hfresh
  | cons s rest ih =>
      intro L h hss hfresh hlast
      cases hss with
      | exprStmt e rest hstr _ hloop =>
          simp at h
          cases he : lowerExpr ρ supply e with
          | none => rw [he] at h; simp at h
          | some p =>
              obtain ⟨v, ie, s1⟩ := p
              rw [he] at h
              simp at h
              cases hr : lowerStmtsCFG bId cont false ρ s1 nextB v true loop rest with
              | none => rw [hr] at h; simp at h
              | some q =>
                  rw [hr] at h
                  simp at h
                  have hs1 : supply ≤ s1 := lower_mono.1 _ _ _ _ _ _ he
                  have hv : v < s1 := lower_result_lt.1 _ _ _ _ _ _ he hfresh
                  have hq := ih _ _ _ _ _ _ _ _ _ hr hloop
                    (FreshAbove.mono ρ supply s1 hs1 hfresh) hv
                  subst h
                  exact hq
      | varDecl id τ init rest hstr _ hloop _ =>
          cases hlo : loop with
          | some _ => simp [hlo] at h
          | none =>
              simp [hlo] at h
              cases he : lowerExpr ρ supply init with
              | none => rw [he] at h; simp at h
              | some p =>
                  obtain ⟨vb, ib, s1⟩ := p
                  rw [he] at h
                  simp at h
                  cases hr : lowerStmtsCFG bId cont false ((id, vb) :: ρ) s1
                      nextB lastVal true none rest with
                  | none => rw [hr] at h; simp at h
                  | some q =>
                      rw [hr] at h
                      simp at h
                      have hs1 : supply ≤ s1 := lower_mono.1 _ _ _ _ _ _ he
                      have hvb : vb < s1 := lower_result_lt.1 _ _ _ _ _ _ he hfresh
                      have hfr1 : FreshAbove ((id, vb) :: ρ) s1 := by
                        intro j v hmem
                        simp only [List.mem_cons, Prod.mk.injEq] at hmem
                        rcases hmem with ⟨rfl, rfl⟩ | hmem
                        · exact hvb
                        · exact Nat.lt_of_lt_of_le (hfresh _ _ hmem) hs1
                      have hq := ih _ _ _ _ _ _ _ _ _ hr hloop hfr1
                        (Nat.lt_of_lt_of_le hlast hs1)
                      subst h
                      exact hq
      | assign id e rest hstr _ hloop _ =>
          simp at h
          cases he : lowerExpr ρ supply e with
          | none => rw [he] at h; simp at h
          | some p =>
              obtain ⟨v, ie, s1⟩ := p
              rw [he] at h
              simp at h
              cases hr : lowerStmtsCFG bId cont false (updAssoc ρ id v) s1
                  nextB lastVal true loop rest with
              | none => rw [hr] at h; simp at h
              | some q =>
                  rw [hr] at h
                  simp at h
                  have hs1 : supply ≤ s1 := lower_mono.1 _ _ _ _ _ _ he
                  have hv : v < s1 := lower_result_lt.1 _ _ _ _ _ _ he hfresh
                  have hfr1 : FreshAbove (updAssoc ρ id v) s1 := by
                    intro j w hmem
                    rcases updAssoc_mem ρ id v j w hmem with ⟨rfl, rfl⟩ | hmem
                    · exact hv
                    · exact Nat.lt_of_lt_of_le (hfresh _ _ hmem) hs1
                  have hq := ih _ _ _ _ _ _ _ _ _ hr hloop hfr1
                    (Nat.lt_of_lt_of_le hlast hs1)
                  subst h
                  exact hq
      | nop rest hloop =>
          simp only [lowerStmtsCFG] at h
          exact ih _ _ _ _ _ _ _ _ L h hloop hfresh hlast
      | ifStmt c th el rest hstr _ hath hael hloop _ _ =>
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
                  cases he : lowerStmtsCFG (nextB + 1) (some (nextB + 2))
                      true ρ lt.supply lt.next lastVal false loop el with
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
                      cases hr : lowerStmtsCFG (nextB + 2) cont false ρ
                          (le.supply + 1) le.next le.supply true loop rest with
                      | none => rw [hr] at h; simp at h
                      | some lr =>
                          rw [hr] at h
                          simp only [] at h
                          have hs1 : supply ≤ s1 := lower_mono.1 _ _ _ _ _ _ heC
                          have hlt : s1 ≤ lt.supply :=
                            (lowerStmtsCFG_arm_inv budget _ _ _ _ _ _ _ _ _ _ ht
                              hath).2.1
                          have hle : lt.supply ≤ le.supply :=
                            (lowerStmtsCFG_arm_inv budget _ _ _ _ _ _ _ _ _ _ he
                              hael).2.1
                          have hq := ih _ _ _ _ _ _ _ _ _ hr hloop
                            (FreshAbove.mono ρ supply (le.supply + 1) (by omega)
                              hfresh)
                            (Nat.lt_succ_self _)
                          obtain rfl := Option.some.inj h
                          dsimp only at ⊢
                          exact hq
      | ifStmtBreak c th el rest hstr _ hath hael hloop _ =>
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
                  cases he : lowerStmtsCFG (nextB + 1) (some (nextB + 2))
                      true ρ lt.supply lt.next lastVal false loop el with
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
                      cases hr : lowerStmtsCFG (nextB + 2) cont false ρ
                          (le.supply + 1) le.next le.supply true loop rest with
                      | none => rw [hr] at h; simp at h
                      | some lr =>
                          rw [hr] at h
                          simp only [] at h
                          have hs1 : supply ≤ s1 := lower_mono.1 _ _ _ _ _ _ heC
                          have hlt : s1 ≤ lt.supply :=
                            (lowerStmtsCFG_arm_inv budget _ _ _ _ _ _ _ _ _ _ ht
                              hath).2.1
                          have hle : lt.supply ≤ le.supply :=
                            (lowerStmtsCFG_arm_inv budget _ _ _ _ _ _ _ _ _ _ he
                              hael).2.1
                          have hq := ih _ _ _ _ _ _ _ _ _ hr hloop
                            (FreshAbove.mono ρ supply (le.supply + 1) (by omega)
                              hfresh)
                            (Nat.lt_succ_self _)
                          obtain rfl := Option.some.inj h
                          dsimp only at ⊢
                          exact hq
      | returnStmt e rest hstr _ =>
          simp at h
          cases he : lowerExpr ρ supply e with
          | none => rw [he] at h; simp at h
          | some p =>
              obtain ⟨v, ie, s1⟩ := p
              rw [he] at h
              simp at h
              subst h
              exact FreshAbove.mono ρ supply s1
                (lower_mono.1 _ _ _ _ _ _ he) hfresh
      | breakStmt rest hloop =>
          cases hlo : loop with
          | none => simp [hlo] at h
          | some info =>
              simp only [lowerStmtsCFG, hlo] at h
              cases hc : carryCopies ρ info.carried with
              | none => simp [hc] at h
              | some copies =>
                  simp [hc] at h
                  subst h
                  exact hfresh
      | continueStmt rest hloop =>
          cases hlo : loop with
          | none => simp [hlo] at h
          | some info =>
              simp only [lowerStmtsCFG, hlo] at h
              cases hc : carryCopies ρ info.carried with
              | none => simp [hc] at h
              | some copies =>
                  simp [hc] at h
                  subst h
                  exact hfresh


end Morph.HIRToMIRCorrect
