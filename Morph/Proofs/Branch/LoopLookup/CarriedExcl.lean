/- Copyright 2024-2025 The Morph Project Authors
SPDX-License-Identifier: Apache-2.0
-/
import Morph.Proofs.Branch.LoopLookup.Carried

/-! ## CarriedExcl (split from `LoopLookup`) -/

namespace Morph.HIRToMIRCorrect
open Morph.Core
open Morph.HIRToMIR
open Morph.MIR
open Morph.Frontend.HIREval
open Morph.Frontend.HIRInterp

 /- Carried pairs come from the input id list. -/
theorem mkCarried_mem_ids (ids : List HIR.Id) :
    ∀ (ρ : List (HIR.Id × ValId)) (s : Nat) (cs : List (HIR.Id × ValId))
      (s' : Nat) (ρ' : List (HIR.Id × ValId)) (id : HIR.Id) (r : ValId),
      mkCarried ρ s ids = some (cs, s', ρ') →
      (id, r) ∈ cs → id ∈ ids := by
  intro ρ s cs s' ρ' id r h hmem
  induction ids generalizing ρ s cs s' ρ' with
  | nil =>
      simp only [mkCarried] at h
      obtain ⟨rfl, rfl, rfl⟩ := h
      simp at hmem
  | cons hd tl ih =>
      simp only [mkCarried] at h
      cases hρ : rhoLookup ρ hd with
      | none => rw [hρ] at h; simp at h
      | some v =>
          rw [hρ] at h
          cases hrec : mkCarried (updAssoc ρ hd s) (s + 1) tl with
          | none => rw [hrec] at h; simp at h
          | some q =>
              obtain ⟨cs', s'', ρ''⟩ := q
              rw [hrec] at h
              simp only [] at h
              obtain ⟨rfl, rfl, rfl⟩ := Option.some.inj h
              simp only [List.mem_cons] at hmem ⊢
              rcases hmem with hmem | hmem
              · obtain ⟨rfl, rfl⟩ := Prod.mk.inj hmem
                exact Or.inl rfl
              · exact Or.inr (ih _ _ _ _ _ hrec hmem)

/-- Assign-chains from a base env: every entry is the base with some updates,
each update at a register at or above `lo`. Body exits lower to such chains
over `ρb` (`assign` steps extend, everything else preserves). -/
inductive IsChain (base : List (HIR.Id × ValId)) (lo : Nat) :
    List (HIR.Id × ValId) → Prop where
  | base : IsChain base lo base
  | step (E : List (HIR.Id × ValId)) (aid : HIR.Id) (v : ValId) :
      IsChain base lo E → lo ≤ v → IsChain base lo (updAssoc E aid v)

/-- Peeling an assign-chain below `lo` recovers the base lookup: updates all
write at or above `lo`, so a small-reg hit must come from the base. -/
theorem isChain_peel (base : List (HIR.Id × ValId)) (lo : Nat)
    (E : List (HIR.Id × ValId)) (hc : IsChain base lo E) (id' : HIR.Id)
    (r : ValId) (hlook : rhoLookup E id' = some r) (hlt : r < lo) :
    rhoLookup base id' = some r := by
  induction hc with
  | base => exact hlook
  | step E aid v _ hv ih =>
      by_cases heq : id' = aid
      · rw [heq] at hlook ⊢
        rw [rhoLookup_updAssoc_id] at hlook
        cases hρ : rhoLookup E aid with
        | none => rw [hρ] at hlook; simp at hlook
        | some u0 =>
            rw [hρ] at hlook
            simp only [Option.map_some] at hlook
            have hrv : v = r := Option.some.inj hlook
            have hle : lo ≤ r := by rw [←hrv]; exact hv
            exact absurd (Nat.lt_of_le_of_lt hle hlt) (Nat.lt_irrefl _)
      · rw [rhoLookup_updAssoc_ne (fun hh => heq hh.symm)] at hlook
        exact ih hlook

/-- Body exits are exclusive over the carried set: a carried register resolves
only its own id. The exit env is an assign-chain over `ρb`; peeling below the
body-entry supply recovers the `ρb` lookup, and `F2` plus register injectivity
close it. -/
theorem lowerStmtsCFG_loopBody_carriedExcl (budget : Nat) :
    ∀ (bId : MIR.BlockId) (contB : MIR.BlockId) (ρ : List (HIR.Id × ValId))
      (supply nextB : Nat) (lastVal : ValId) (loop : Option LoopInfo)
      (info : LoopInfo)
      (base : List (HIR.Id × ValId)) (lo spre : Nat)
      (carried : List (HIR.Id × ValId)) (sA : Nat) (ρb : List (HIR.Id × ValId))
      (preρ : List (HIR.Id × ValId)) (INPUT : List HIR.Id)
      (ss : List HIR.Stmt) (L : Lowered)
      (_hc : IsChain base lo ρ)
      (id : HIR.Id) (r : ValId) (id' : HIR.Id),
      loop = some info →
      lowerStmtsCFG bId (some contB) false ρ supply nextB lastVal true loop ss =
        some L →
      LoopStmts budget ss →
      lo ≤ supply →
      base = ρb →
      (∀ q ∈ carried, q.2 < lo) →
      mkCarried preρ spre INPUT = some (carried, sA, ρb) →
      FreshAbove preρ spre →
      (id, r) ∈ carried →
      rhoLookup L.ρ id' = some r →
      id' = id := by
  intro bId contB ρ supply nextB lastVal loop info base lo spre carried sA ρb
    preρ INPUT ss L hc id r id' hloop h hss hlo_le hbase hloCar hmk hfresh hmem hlook
  induction ss generalizing bId contB ρ supply nextB lastVal loop info L hc id' with
  | nil =>
      cases hss with
      | nil =>
          simp only [lowerStmtsCFG.eq_def] at h
          obtain rfl := Option.some.inj h
          have hbase' : rhoLookup base id' = some r :=
            isChain_peel base lo ρ hc id' r hlook (hloCar (id, r) hmem)
          rw [hbase] at hbase'
          have hmem' : (id', r) ∈ carried :=
            mkCarried_lookup_high hfresh hmk hbase'
              (mkCarried_mem_lo hmk hmem)
          exact (mkCarried_reg_inj hmk hmem hmem').symm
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
                  have hlookQ : rhoLookup q.ρ id' = some r := hlook
                  have hlo_le' : lo ≤ s1 :=
                    Nat.le_trans hlo_le (lower_mono.1 _ _ _ _ _ _ he)
                  exact ih _ _ _ _ _ _ _ _ _ hc _ hloop hr hrs hlo_le' hlookQ
      | varDecl vd τ init rest hstr _ hrs _ =>
          cases hlo : loop with
          | none => rw [hloop] at hlo; simp at hlo
          | some inf =>
              simp only [lowerStmtsCFG, hlo] at h
              simp at h
      | assign aid e rest hstr _ hrs hfree =>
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
                  have hlookQ : rhoLookup q.ρ id' = some r := hlook
                  have hv : lo ≤ v :=
                    Nat.le_trans hlo_le
                      (lowerExpr_result_ge ρ supply e v ie s1 hstr hfree he)
                  have hc' : IsChain base lo (updAssoc ρ aid v) :=
                    IsChain.step ρ aid v hc hv
                  have hlo_le' : lo ≤ s1 :=
                    Nat.le_trans hlo_le (lower_mono.1 _ _ _ _ _ _ he)
                  exact ih _ _ _ _ _ _ _ _ _ hc' _ hloop hr hrs hlo_le' hlookQ
      | nop rest hrs =>
          simp only [lowerStmtsCFG] at h
          cases hr : lowerStmtsCFG bId (some contB) false ρ supply nextB lastVal true loop rest with
          | none => rw [hr] at h; simp at h
          | some q =>
              rw [hr] at h
              obtain rfl := Option.some.inj h
              have hlookQ : rhoLookup q.ρ id' = some r := hlook
              exact ih _ _ _ _ _ _ _ _ _ hc _ hloop hr hrs hlo_le hlookQ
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
                          have hlookQ : rhoLookup lr.ρ id' = some r := hlook
                          have hle1 : s1 ≤ lt.supply :=
                            (lowerStmtsCFG_arm_inv budget _ _ _ _ _ _ _ _ _ _ ht hath).2.1
                          have hle2 : lt.supply ≤ le.supply :=
                            (lowerStmtsCFG_arm_inv budget _ _ _ _ _ _ _ _ _ _ he hael).2.1
                          have hlo_le' : lo ≤ le.supply + 1 := by
                            have h1 : lo ≤ supply := hlo_le
                            have h2 : supply ≤ s1 := lower_mono.1 _ _ _ _ _ _ heC
                            omega
                          exact ih _ _ _ _ _ _ _ _ _ hc _ hloop hr hrs hlo_le' hlookQ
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
                          have hlookQ : rhoLookup lr.ρ id' = some r := hlook
                          have hle1 : s1 ≤ lt.supply :=
                            (lowerStmtsCFG_arm_inv budget _ _ _ _ _ _ _ _ _ _ ht hath).2.1
                          have hle2 : lt.supply ≤ le.supply :=
                            (lowerStmtsCFG_arm_inv budget _ _ _ _ _ _ _ _ _ _ he hael).2.1
                          have hlo_le' : lo ≤ le.supply + 1 := by
                            have h1 : lo ≤ supply := hlo_le
                            have h2 : supply ≤ s1 := lower_mono.1 _ _ _ _ _ _ heC
                            omega
                          exact ih _ _ _ _ _ _ _ _ _ hc _ hloop hr hrs hlo_le' hlookQ
      | returnStmt e rest hstr _ =>
          simp only [lowerStmtsCFG] at h
          cases he : lowerExpr ρ supply e with
          | none => rw [he] at h; simp at h
          | some p =>
              obtain ⟨v, ie, s1⟩ := p
              rw [he] at h
              simp only [] at h
              obtain rfl := Option.some.inj h
              have hbase' : rhoLookup base id' = some r :=
                isChain_peel base lo ρ hc id' r hlook (hloCar (id, r) hmem)
              rw [hbase] at hbase'
              have hmem' : (id', r) ∈ carried :=
                mkCarried_lookup_high hfresh hmk hbase'
                  (mkCarried_mem_lo hmk hmem)
              exact (mkCarried_reg_inj hmk hmem hmem').symm
      | breakStmt rest _ =>
          cases hlo : loop with
          | none => rw [hloop] at hlo; simp at hlo
          | some inf =>
              simp only [lowerStmtsCFG, hlo] at h
              cases hcry : carryCopies ρ inf.carried with
              | none => rw [hcry] at h; simp at h
              | some copies =>
                  rw [hcry] at h
                  obtain rfl := Option.some.inj h
                  have hbase' : rhoLookup base id' = some r :=
                    isChain_peel base lo ρ hc id' r hlook (hloCar (id, r) hmem)
                  rw [hbase] at hbase'
                  have hmem' : (id', r) ∈ carried :=
                    mkCarried_lookup_high hfresh hmk hbase'
                      (mkCarried_mem_lo hmk hmem)
                  exact (mkCarried_reg_inj hmk hmem hmem').symm
      | continueStmt rest _ =>
          cases hlo : loop with
          | none => rw [hloop] at hlo; simp at hlo
          | some inf =>
              simp only [lowerStmtsCFG, hlo] at h
              cases hcry : carryCopies ρ inf.carried with
              | none => rw [hcry] at h; simp at h
              | some copies =>
                  rw [hcry] at h
                  obtain rfl := Option.some.inj h
                  have hbase' : rhoLookup base id' = some r :=
                    isChain_peel base lo ρ hc id' r hlook (hloCar (id, r) hmem)
                  rw [hbase] at hbase'
                  have hmem' : (id', r) ∈ carried :=
                    mkCarried_lookup_high hfresh hmk hbase'
                      (mkCarried_mem_lo hmk hmem)
                  exact (mkCarried_reg_inj hmk hmem hmem').symm

end Morph.HIRToMIRCorrect
