/- Copyright 2024-2025 The Morph Project Authors
SPDX-License-Identifier: Apache-2.0
-/
import Morph.Proofs.Branch.Infra.BranchStep

/-! ## InstrsPure (split from `Infra`) -/

namespace Morph.HIRToMIRCorrect

open Morph.Core
open Morph.HIRToMIR
open Morph.MIR
open Morph.Frontend.HIREval
open Morph.Frontend.HIRInterp

/-- A lowered entry block never starts with a phi: `L.instrs` is expression
code (`lower_isPure`), and phis only appear in join blocks, which live in
`L.blocks`. The worker uses it to run entry instructions edge-blind via
`execInstrsFullFromIn_of_noPhi`. The induction is on the list, not the
fragment predicates: `L.instrs` depends only on the spine (never on arms),
so the `if` case needs no induction hypothesis. -/
theorem lowerStmtsCFG_instrs_pure :
    ∀ (bId : MIR.BlockId) (cont : Option MIR.BlockId) (arm : Bool)
      (ρ : List (HIR.Id × ValId)) (supply nextB : Nat) (lastVal : ValId)
      (hasVal : Bool) (ss : List HIR.Stmt) (L : Lowered),
      lowerStmtsCFG bId cont arm ρ supply nextB lastVal hasVal none ss = some L →
      ∀ i ∈ L.instrs, IsPure i := by
  intro bId cont arm ρ supply nextB lastVal hasVal ss
  induction ss generalizing bId cont arm ρ supply nextB lastVal hasVal with
  | nil =>
      intro L h i hi
      cases arm with
      | true =>
          cases hasVal with
          | false =>
              simp only [lowerStmtsCFG.eq_def] at h
              obtain rfl := Option.some.inj h
              dsimp only at hi
              simp only [List.mem_singleton] at hi
              subst hi
              exact IsPure.const _ _
          | true =>
              simp only [lowerStmtsCFG.eq_def] at h
              obtain rfl := Option.some.inj h
              dsimp only at hi
              simp at hi
      | false =>
          simp only [lowerStmtsCFG.eq_def] at h
          obtain rfl := Option.some.inj h
          dsimp only at hi
          simp at hi
  | cons s rest ih =>
      cases s with
      | exprStmt e =>
          intro L h i hi
          simp only [lowerStmtsCFG] at h
          cases he : lowerExpr ρ supply e with
          | none => rw [he] at h; simp at h
          | some p =>
              obtain ⟨v0, ie, s1⟩ := p
              rw [he] at h
              simp only [] at h
              cases hr : lowerStmtsCFG bId cont arm ρ s1 nextB v0 true none rest with
              | none => rw [hr] at h; simp at h
              | some q =>
                  rw [hr] at h
                  simp only [] at h
                  obtain rfl := Option.some.inj h
                  simp only [List.mem_append] at hi
                  rcases hi with hi | hi
                  · exact lower_isPure.1 _ _ _ _ _ _ he _ hi
                  · exact ih _ _ _ _ _ _ _ _ _ hr _ hi
      | varDecl id τ init =>
          intro L h i hi
          cases arm with
          | true =>
              -- Phase B: top-level arms (`loop = none` here) may bind; the
              -- emitted code is expression code either way.
              simp only [lowerStmtsCFG] at h
              cases he : lowerExpr ρ supply init with
              | none => rw [he] at h; simp at h
              | some p =>
                  obtain ⟨vb, ib, s1⟩ := p
                  rw [he] at h
                  simp only [] at h
                  cases hr : lowerStmtsCFG bId cont true ((id, vb) :: ρ) s1
                      nextB lastVal true none rest with
                  | none => rw [hr] at h; simp at h
                  | some q =>
                      rw [hr] at h
                      simp only [] at h
                      obtain rfl := Option.some.inj h
                      simp only [List.mem_append] at hi
                      rcases hi with hi | hi
                      · exact lower_isPure.1 _ _ _ _ _ _ he _ hi
                      · exact ih _ _ _ _ _ _ _ _ _ hr _ hi
          | false =>
              simp only [lowerStmtsCFG] at h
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
                      obtain rfl := Option.some.inj h
                      simp only [List.mem_append] at hi
                      rcases hi with hi | hi
                      · exact lower_isPure.1 _ _ _ _ _ _ he _ hi
                      · exact ih _ _ _ _ _ _ _ _ _ hr _ hi
      | assign id e =>
          intro L h i hi
          cases arm with
          | true =>
              -- Phase B: top-level arms (`loop = none` here) may bind; the
              -- emitted code is expression code either way.
              simp only [lowerStmtsCFG] at h
              cases he : lowerExpr ρ supply e with
              | none => rw [he] at h; simp at h
              | some p =>
                  obtain ⟨v, ie, s1⟩ := p
                  rw [he] at h
                  simp only [] at h
                  cases hr : lowerStmtsCFG bId cont true (updAssoc ρ id v)
                      s1 nextB lastVal true none rest with
                  | none => rw [hr] at h; simp at h
                  | some q =>
                      rw [hr] at h
                      simp only [] at h
                      obtain rfl := Option.some.inj h
                      simp only [List.mem_append] at hi
                      rcases hi with hi | hi
                      · exact lower_isPure.1 _ _ _ _ _ _ he _ hi
                      · exact ih _ _ _ _ _ _ _ _ _ hr _ hi
          | false =>
              simp only [lowerStmtsCFG] at h
              cases he : lowerExpr ρ supply e with
              | none => rw [he] at h; simp at h
              | some p =>
                  obtain ⟨v, ie, s1⟩ := p
                  rw [he] at h
                  simp only [] at h
                  cases hr : lowerStmtsCFG bId cont false (updAssoc ρ id v)
                      s1 nextB lastVal true none rest with
                  | none => rw [hr] at h; simp at h
                  | some q =>
                      rw [hr] at h
                      simp only [] at h
                      obtain rfl := Option.some.inj h
                      simp only [List.mem_append] at hi
                      rcases hi with hi | hi
                      · exact lower_isPure.1 _ _ _ _ _ _ he _ hi
                      · exact ih _ _ _ _ _ _ _ _ _ hr _ hi
      | nop =>
          intro L h i hi
          simp only [lowerStmtsCFG] at h
          cases hr : lowerStmtsCFG bId cont arm ρ supply nextB lastVal
              hasVal none rest with
          | none => rw [hr] at h; simp at h
          | some q =>
              rw [hr] at h
              obtain rfl := Option.some.inj h
              exact ih _ _ _ _ _ _ _ _ _ hr _ hi
      | ifStmt c th el =>
          intro L h i hi
          simp only [lowerStmtsCFG] at h
          cases heC : lowerExpr ρ supply c with
          | none => rw [heC] at h; simp at h
          | some p =>
              obtain ⟨vc, ic, s1⟩ := p
              rw [heC] at h
              simp only [] at h
              cases ht : lowerStmtsCFG nextB (some (nextB + 2)) true ρ s1
                  (nextB + 3) lastVal false none th with
              | none => rw [ht] at h; simp at h
              | some lt =>
                  rw [ht] at h
                  simp only [] at h
                  cases he : lowerStmtsCFG (nextB + 1) (some (nextB + 2)) true ρ
                      lt.supply lt.next lastVal false none el with
                  | none => rw [he] at h; simp at h
                  | some le =>
                      rw [he] at h
                      simp only [] at h
                      -- Phase B: list induction covers binding arms too, so
                      -- the merge set may be nonempty. Either way the entry
                      -- block holds only the condition code `ic`.
                      cases hm : mergeIds ρ lt.ρ le.ρ with
                      | nil =>
                          rw [hm] at h
                          simp only [] at h
                          cases hr : lowerStmtsCFG (nextB + 2) cont arm ρ
                              (le.supply + 1) le.next le.supply true none rest with
                          | none => rw [hr] at h; simp at h
                          | some lr =>
                              rw [hr] at h
                              simp only [] at h
                              obtain rfl := Option.some.inj h
                              exact lower_isPure.1 _ _ _ _ _ _ heC _ hi
                      | cons hd tl =>
                          rw [hm] at h
                          simp only [] at h
                          cases hmphi : mkMergePhis ρ lt.ρ le.ρ (le.supply + 1)
                              ((lt.blocks.getLast?.map (fun b => b.id)).getD nextB)
                              ((le.blocks.getLast?.map (fun b => b.id)).getD (nextB + 1))
                              (hd :: tl) with
                          | none => rw [hmphi] at h; simp at h
                          | some q =>
                              obtain ⟨mphis, s2, ρm⟩ := q
                              rw [hmphi] at h
                              simp only [] at h
                              cases hr : lowerStmtsCFG (nextB + 2) cont arm ρm
                                  s2 le.next le.supply true none rest with
                              | none => rw [hr] at h; simp at h
                              | some lr =>
                                  rw [hr] at h
                                  simp only [] at h
                                  obtain rfl := Option.some.inj h
                                  exact lower_isPure.1 _ _ _ _ _ _ heC _ hi
      | returnStmt e =>
          intro L h i hi
          simp only [lowerStmtsCFG] at h
          cases he : lowerExpr ρ supply e with
          | none => rw [he] at h; simp at h
          | some p =>
              obtain ⟨v, ie, s1⟩ := p
              rw [he] at h
              simp only [] at h
              obtain rfl := Option.some.inj h
              exact lower_isPure.1 _ _ _ _ _ _ he _ hi
      | «break» =>
          intro L h i hi
          simp only [lowerStmtsCFG] at h
          simp at h
      | «continue» =>
          intro L h i hi
          simp only [lowerStmtsCFG] at h
          simp at h
      | whileLoop c body =>
          intro L h i hi
          simp only [lowerStmtsCFG] at h
          cases hm : mkCarried ρ supply
              ((dedupIds (assignedIds body)).filterMap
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
                      cases hr : lowerStmtsCFG (nextB + 1) cont arm ρb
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
                          | some _ =>
                              rw [hp] at h
                              simp only [] at h
                              obtain rfl := Option.some.inj h
                              simp at hi
      | matchStmt _ _ =>
          intro L h i hi
          simp only [lowerStmtsCFG] at h
          simp at h


end Morph.HIRToMIRCorrect
