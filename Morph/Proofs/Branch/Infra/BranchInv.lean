/- Copyright 2024-2025 The Morph Project Authors
SPDX-License-Identifier: Apache-2.0
-/
import Morph.Proofs.Branch.Infra.BranchFresh

/-! ## BranchInv (split from `Infra`) -/

namespace Morph.HIRToMIRCorrect

open Morph.Core
open Morph.HIRToMIR
open Morph.MIR
open Morph.Frontend.HIREval
open Morph.Frontend.HIRInterp

/-- Master invariant over the straight-line-carrying fragment: supply and
block ids only grow, every produced block id is fresh for the call and
below the returned supply of ids, and the produced ids are duplicate-free.
`arm` is fixed `false`: bindings are allowed and the lowering handles them. -/
theorem lowerStmtsCFG_branch_inv (budget : Nat) :
    ∀ (bId : MIR.BlockId) (cont : Option MIR.BlockId) (ρ : List (HIR.Id × ValId))
      (supply nextB : Nat) (lastVal : ValId) (hasVal : Bool)
      (loop : Option LoopInfo)
      (ss : List HIR.Stmt) (L : Lowered),
      lowerStmtsCFG bId cont false ρ supply nextB lastVal hasVal loop ss = some L →
      BranchStmts budget ss →
      nextB ≤ L.next ∧ supply ≤ L.supply ∧
        (∀ b ∈ L.blocks, nextB ≤ b.id ∧ b.id < L.next) ∧
        (L.blocks.map Block.id).Nodup := by
  intro bId cont ρ supply nextB lastVal hasVal loop ss
  induction ss generalizing bId cont ρ supply nextB lastVal hasVal loop with
  | nil =>
      intro L h hss
      cases hss with
      | nil =>
          simp only [lowerStmtsCFG.eq_def] at h
          simp at h
          subst h
          exact ⟨Nat.le_refl _, Nat.le_refl _, fun b hb => by simp at hb,
            List.nodup_nil⟩
  | cons s rest ih =>
      intro L h hss
      cases hss with
      | cons hs hrs =>
          cases hs with
          | exprStmt e hstr _ =>
              simp at h
              cases he : lowerExpr ρ supply e with
              | none => rw [he] at h; simp at h
              | some p =>
                  obtain ⟨v0, ie, s1⟩ := p
                  rw [he] at h
                  simp at h
                  cases hr : lowerStmtsCFG bId cont false ρ s1 nextB v0 true loop rest with
                  | none => rw [hr] at h; simp at h
                  | some q =>
                      rw [hr] at h
                      simp at h
                      subst h
                      have hs1 : supply ≤ s1 := lower_mono.1 _ _ _ _ _ _ he
                      obtain ⟨hmn, hms, hbnd, hnod⟩ := ih _ _ _ _ _ _ _ _ _ hr hrs
                      exact ⟨hmn, Nat.le_trans hs1 hms, hbnd, hnod⟩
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
                      simp at h
                      cases hr : lowerStmtsCFG bId cont false ((id, vb) :: ρ) s1
                          nextB lastVal true none rest with
                      | none => rw [hr] at h; simp at h
                      | some q =>
                          rw [hr] at h
                          simp at h
                          subst h
                          have hs1 : supply ≤ s1 := lower_mono.1 _ _ _ _ _ _ he
                          obtain ⟨hmn, hms, hbnd, hnod⟩ := ih _ _ _ _ _ _ _ _ _ hr hrs
                          exact ⟨hmn, Nat.le_trans hs1 hms, hbnd, hnod⟩
          | assign id e hstr _ =>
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
                      subst h
                      have hs1 : supply ≤ s1 := lower_mono.1 _ _ _ _ _ _ he
                      obtain ⟨hmn, hms, hbnd, hnod⟩ := ih _ _ _ _ _ _ _ _ _ hr hrs
                      exact ⟨hmn, Nat.le_trans hs1 hms, hbnd, hnod⟩
          | nop =>
              simp at h
              cases hr : lowerStmtsCFG bId cont false ρ supply nextB
                  lastVal hasVal loop rest with
              | none => rw [hr] at h; simp at h
              | some q =>
                  rw [hr] at h
                  simp at h
                  subst h
                  obtain ⟨hmn, hms, hbnd, hnod⟩ := ih _ _ _ _ _ _ _ _ _ hr hrs
                  exact ⟨hmn, hms, hbnd, hnod⟩
          | ifStmt c th el hstr _ hath hael =>
              -- Peel with `unfold`, never `simp`: full `simp` normalizes the
              -- block assembly (`[T] ++ X` to `T :: X`), breaking the syntactic
              -- match the membership split and `if_assembly_nodup` need.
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
                              obtain rfl := Option.some.inj h
                              dsimp only at ⊢
                              have hs1 : supply ≤ s1 :=
                                lower_mono.1 _ _ _ _ _ _ heC
                              obtain ⟨hmnt, hmst, hbndt, hnodt⟩ :=
                                lowerStmtsCFG_arm_inv budget _ _ _ _ _ _ _ _ _ _ ht hath
                              obtain ⟨hmne, hmse, hbnde, hnode⟩ :=
                                lowerStmtsCFG_arm_inv budget _ _ _ _ _ _ _ _ _ _ he
                                  hael
                              obtain ⟨hmnr, hmsr, hbndr, hnodr⟩ :=
                                ih _ _ _ _ _ _ _ _ _ hr hrs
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
                      exact ⟨Nat.le_refl _, Nat.le_refl _, fun b hb => by simp at hb,
                        List.nodup_nil⟩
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
                      exact ⟨Nat.le_refl _, Nat.le_refl _, fun b hb => by simp at hb,
                        List.nodup_nil⟩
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
                                      obtain rfl := Option.some.inj h
                                      dsimp only at ⊢
                                      have hsA : supply ≤ sA := mkCarried_le hm
                                      have hs1 : sA ≤ s1 :=
                                        lower_mono.1 _ _ _ _ _ _ heC
                                      obtain ⟨hmnb, hmsb, hbndb, hnodlb⟩ :=
                                        lowerStmtsCFG_loopBody_inv budget _ _ _ _ _ _ _ _ _ _ hb hloop
                                      obtain ⟨hmnr, hmsr, hbndr, hnodr⟩ :=
                                        ih _ _ _ _ _ _ _ _ _ hr hrs
                                      refine ⟨by omega, by omega, ?_, ?_⟩
                                      · intro b hb
                                        simp only [List.mem_append, List.mem_singleton] at hb
                                        rcases hb with ((((hb | rfl) | rfl) | rfl) | hb)
                                        · obtain ⟨hlo, hhi⟩ := hbndb b hb
                                          exact ⟨by omega,
                                            Nat.lt_of_lt_of_le hhi (by omega)⟩
                                        · exact ⟨Nat.le_add_right _ _,
                                            Nat.lt_of_lt_of_le
                                              (show nextB + 2 < lb.next from by omega)
                                              hmnr⟩
                                        · exact ⟨Nat.le_refl _,
                                            Nat.lt_of_lt_of_le
                                              (show nextB < lb.next from by omega)
                                              hmnr⟩
                                        · exact ⟨Nat.le_succ _,
                                            Nat.lt_of_lt_of_le
                                              (show nextB + 1 < lb.next from by omega)
                                              hmnr⟩
                                        · obtain ⟨hlo, hhi⟩ := hbndr b hb
                                          exact ⟨by omega,
                                            Nat.lt_of_lt_of_le hhi (by omega)⟩
                                      · exact while_assembly_nodup hmnb hmnr hbndb hbndr
                                          rfl rfl rfl hnodlb hnodr
      | returnStmt e _ hstr _ =>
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


/-! ## The boundary is real

The four facts below are the ones an auditor would ask for: `if` is in, nesting
is in, a loop body is in (nesting is not), and a binding arm is out (until C2c). -/

/-- A two-arm `return` program is in the fragment. -/
example :
    BranchStmts 256
      [.ifStmt (.lit (.bool true)) [.returnStmt (.lit (.int 1))]
        [.returnStmt (.lit (.int 2))]] :=
  .cons (.ifStmt (.lit (.bool true)) _ _
    (.lit _) (by simp [SLWeight])
    (.returnStmt _ _ (.lit _) (by simp [SLWeight]))
    (.returnStmt _ _ (.lit _) (by simp [SLWeight]))) .nil

/-- Nested `if`s: the arms are fragments in their own right. -/
example :
    BranchStmts 256
      [.ifStmt (.lit (.bool true))
        [.ifStmt (.lit (.bool false)) [.nop] []]
        []] :=
  .cons (.ifStmt (.lit (.bool true)) _ _
    (.lit _) (by simp [SLWeight])
    (.ifStmt (.lit (.bool false)) _ _ _
      (.lit _) (by simp [SLWeight]) (.nop [] .nil) .nil .nil)
    .nil) .nil

/-- A loop with an empty body is in the fragment (C7): the header carries
nothing and the body is one empty block. -/
example : BranchStmts 256 [.whileLoop (.lit (.bool true)) []] :=
  .cons (.whileStmt _ _ (.lit _) (by simp [SLWeight]) .nil) .nil

/-- Nesting is outside the fragment: `LoopStmts` has no `while` arm, so the
inner loop cannot unify with any body constructor. -/
example : ¬ BranchStmts 256
    [.whileLoop (.lit (.bool true)) [.whileLoop (.lit (.bool false)) []]] := by
  intro h
  cases h with
  | cons hs _ =>
      cases hs with
      | whileStmt _ _ _ _ hloop => cases hloop

/-- A binding `if` arm is outside the fragment: `ArmStmts` has no `varDecl`. -/
example : ¬ ArmStmts 256 [.varDecl ⟨0, "x"⟩ Typ.intType (.lit (.int 1))] := by
  intro h
  cases h

/-! ## C3 worker helpers: inversions, one-block steps, phi pairs

Loop 175. The worker induction (next) mirrors `lowerStmts_total`: list
induction for the body, predicate induction for the arms, expression steps
via `lower_total.1`, environment preservation via `RelEnv_exec`. What is new
is block dispatch, so these helpers isolate it: projection-style inversions
(the `StraightStmts_*` idiom — `cases` on the predicate never touches the
locals the worker still needs), one-block unfold equations for each
terminator, the join's phi pair firing on the taken edge, and the bridge
from edge-aware execution back to `execInstrsFull` for phi-free expression
code. -/

theorem BranchStep_exprStmt {budget : Nat} {e : HIR.Expr}
    (h : BranchStep budget (.exprStmt e)) :
    IsStraight e ∧ SLWeight e < budget := by
  cases h with
  | exprStmt _ hs hb => exact ⟨hs, hb⟩

theorem BranchStep_varDecl {budget : Nat} {id : HIR.Id} {τ : Typ}
    {init : HIR.Expr} (h : BranchStep budget (.varDecl id τ init)) :
    IsStraight init ∧ SLWeight init < budget := by
  cases h with
  | varDecl _ _ _ hs hb => exact ⟨hs, hb⟩


end Morph.HIRToMIRCorrect
