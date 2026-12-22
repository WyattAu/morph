/- Copyright 2024-2025 The Morph Project Authors
SPDX-License-Identifier: Apache-2.0
-/
import Morph.Proofs.Branch.Infra.Freshness

/-! ## BranchFresh (split from `Infra`) -/

namespace Morph.HIRToMIRCorrect

open Morph.Core
open Morph.HIRToMIR
open Morph.MIR
open Morph.Frontend.HIREval
open Morph.Frontend.HIRInterp

/-- Freshness is preserved by branch lowering: the `branch_inv` induction
with a freshness conclusion. The `whileStmt` body cites `loopBody_fresh`
(exactly as `branch_inv` cites `loopBody_inv`); arms cite `arm_fresh`. -/
theorem lowerStmtsCFG_branch_fresh (budget : Nat) :
    ∀ (bId : MIR.BlockId) (cont : Option MIR.BlockId) (ρ : List (HIR.Id × ValId))
      (supply nextB : Nat) (lastVal : ValId) (hasVal : Bool)
      (loop : Option LoopInfo)
      (ss : List HIR.Stmt) (L : Lowered),
      lowerStmtsCFG bId cont false ρ supply nextB lastVal hasVal loop ss = some L →
      BranchStmts budget ss →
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
      | cons hs hrs =>
          cases hs with
          | exprStmt e hstr _ =>
              simp only [lowerStmtsCFG] at h
              cases he : lowerExpr ρ supply e with
              | none => rw [he] at h; simp at h
              | some p =>
                  obtain ⟨v, ie, s1⟩ := p
                  rw [he] at h
                  simp only [] at h
                  cases hr : lowerStmtsCFG bId cont false ρ s1 nextB v true loop rest with
                  | none => rw [hr] at h; simp at h
                  | some q =>
                      rw [hr] at h
                      simp only [] at h
                      have hs1 : supply ≤ s1 := lower_mono.1 _ _ _ _ _ _ he
                      have hv : v < s1 := lower_result_lt.1 _ _ _ _ _ _ he hfresh
                      have hq := ih _ _ _ _ _ _ _ _ _ hr hrs
                        (FreshAbove.mono ρ supply s1 hs1 hfresh) hv
                      obtain rfl := Option.some.inj h
                      exact hq
          | varDecl id τ init hstr _ =>
              cases hlo : loop with
              | some _ => simp [hlo] at h
              | none =>
                  simp [hlo] at h
                  cases he : lowerExpr ρ supply init with
                  | none => rw [he] at h; simp at h
                  | some p =>
                      obtain ⟨vb, ib, s1⟩ := p
                      rw [he] at h
                      simp only [] at h
                      cases hr : lowerStmtsCFG bId cont false ((id, vb) :: ρ) s1
                          nextB lastVal true none rest with
                      | none => rw [hr] at h; simp at h
                      | some q =>
                          rw [hr] at h
                          simp only [] at h
                          have hs1 : supply ≤ s1 := lower_mono.1 _ _ _ _ _ _ he
                          have hvb : vb < s1 := lower_result_lt.1 _ _ _ _ _ _ he hfresh
                          have hfr1 : FreshAbove ((id, vb) :: ρ) s1 := by
                            intro j v hmem
                            simp only [List.mem_cons, Prod.mk.injEq] at hmem
                            rcases hmem with ⟨rfl, rfl⟩ | hmem
                            · exact hvb
                            · exact Nat.lt_of_lt_of_le (hfresh _ _ hmem) hs1
                          have hq := ih _ _ _ _ _ _ _ _ _ hr hrs hfr1
                            (Nat.lt_of_lt_of_le hlast hs1)
                          obtain rfl := Option.some.inj h
                          exact hq
          | assign id e hstr _ =>
              simp only [lowerStmtsCFG] at h
              cases he : lowerExpr ρ supply e with
              | none => rw [he] at h; simp at h
              | some p =>
                  obtain ⟨v, ie, s1⟩ := p
                  rw [he] at h
                  simp only [] at h
                  cases hr : lowerStmtsCFG bId cont false (updAssoc ρ id v) s1
                      nextB lastVal true loop rest with
                  | none => rw [hr] at h; simp at h
                  | some q =>
                      rw [hr] at h
                      simp only [] at h
                      have hs1 : supply ≤ s1 := lower_mono.1 _ _ _ _ _ _ he
                      have hv : v < s1 := lower_result_lt.1 _ _ _ _ _ _ he hfresh
                      have hfr1 : FreshAbove (updAssoc ρ id v) s1 := by
                        intro j w hmem
                        rcases updAssoc_mem ρ id v j w hmem with ⟨rfl, rfl⟩ | hmem
                        · exact hv
                        · exact Nat.lt_of_lt_of_le (hfresh _ _ hmem) hs1
                      have hq := ih _ _ _ _ _ _ _ _ _ hr hrs hfr1
                        (Nat.lt_of_lt_of_le hlast hs1)
                      obtain rfl := Option.some.inj h
                      exact hq
          | nop =>
              simp only [lowerStmtsCFG] at h
              exact ih _ _ _ _ _ _ _ _ _ h hrs hfresh hlast
          | ifStmt c th el hstr _ hath hael =>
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
                              have hq := ih _ _ _ _ _ _ _ _ _ hr hrs
                                (FreshAbove.mono ρ supply (le.supply + 1) (by omega)
                                  hfresh)
                                (Nat.lt_succ_self _)
                              obtain rfl := Option.some.inj h
                              dsimp only at ⊢
                              exact hq
          | breakStmt =>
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
          | continueStmt =>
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
          | whileStmt c body hstr _ hloop =>
              cases hlo : loop with
              | some info => simp [hlo] at h
              | none =>
                  rw [hlo] at h
                  simp only [lowerStmtsCFG] at h
                  cases hm : mkCarried ρ supply ((dedupIds (assignedIds body)).filterMap
                      (fun id => (rhoLookup ρ id).map (fun _ => id))) with
                  | none => rw [hm] at h; simp at h
                  | some q =>
                      obtain ⟨carried, sA, ρb⟩ := q
                      rw [hm] at h
                      simp only [] at h
                      cases heC : lowerExpr ρb sA c with
                      | none => rw [heC] at h; simp at h
                      | some p =>
                          obtain ⟨vc, ic, s1⟩ := p
                          rw [heC] at h
                          simp only [] at h
                          cases hb : lowerStmtsCFG (nextB + 2) (some nextB) false ρb
                              (s1 + 1) (nextB + 3) s1 true
                              (loop := some ⟨nextB, nextB + 1, carried⟩) body with
                          | none => rw [hb] at h; simp at h
                          | some lb =>
                              rw [hb] at h
                              simp only [] at h
                              cases hr : lowerStmtsCFG (nextB + 1) cont false ρb
                                  (lb.supply + 1) lb.next lb.supply true none rest with
                              | none => rw [hr] at h; simp at h
                              | some lr =>
                                  rw [hr] at h
                                  simp only [] at h
                                  cases hp : mkHeaderPhis ρ bId carried
                                      ((lb.blocks.getLast?.map fun b => b.id).getD
                                        (nextB + 2))
                                      lb.ρ
                                      (backEdgePreds lb nextB) with
                                  | none => rw [hp] at h; simp at h
                                  | some phis =>
                                      rw [hp] at h
                                      simp only [] at h
                                      have hfrb : FreshAbove ρb sA :=
                                        (mkCarried_growth_fresh hfresh hm).2
                                      have hsA : sA ≤ s1 :=
                                        lower_mono.1 _ _ _ _ _ _ heC
                                      have hbody : FreshAbove lb.ρ lb.supply :=
                                        lowerStmtsCFG_loopBody_fresh budget _ _ _ _ _ _ _ _ _ _ hb
                                          hloop
                                          (FreshAbove.mono ρb sA (s1 + 1) (by omega)
                                            hfrb)
                                          (Nat.lt_succ_self _)
                                      have hgrow : s1 + 1 ≤ lb.supply :=
                                        (lowerStmtsCFG_loopBody_inv budget _ _ _ _ _ _ _ _ _ _ hb
                                          hloop).2.1
                                      have hfrb' : FreshAbove ρb (lb.supply + 1) :=
                                        FreshAbove.mono ρb sA (lb.supply + 1)
                                          (by omega) hfrb
                                      have hq := ih _ _ _ _ _ _ _ _ _ hr hrs hfrb'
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


end Morph.HIRToMIRCorrect
