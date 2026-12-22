/- Copyright 2024-2025 The Morph Project Authors
SPDX-License-Identifier: Apache-2.0
-/
import Morph.Proofs.Branch.LoopLookup.StmtLookup

/-! ## ControlLookup (split from `LoopLookup`) -/

namespace Morph.HIRToMIRCorrect
open Morph.Core
open Morph.HIRToMIR
open Morph.MIR
open Morph.Frontend.HIREval
open Morph.Frontend.HIRInterp
section LoopBodyLookupAux

set_option linter.unusedVariables false in
theorem loopBody_lookup_ifStmt (budget : Nat)
    (c : HIR.Expr) (th el rest : List HIR.Stmt)
    (hstr : IsStraight c) (hlt : SLWeight c < budget)
    (hath : ArmStmts budget th) (hael : ArmStmts budget el)
    (hrs : LoopStmts budget rest)
    (hno1 : ArmNoBreak th) (hno2 : ArmNoBreak el)
    (ih : ∀ (bId : MIR.BlockId) (cont : Option MIR.BlockId)
      (ρ : List (HIR.Id × ValId)) (supply nextB : Nat) (lastVal : ValId)
      (hasVal : Bool) (loop : Option LoopInfo) (info : LoopInfo) (L : Lowered),
      loop = some info →
      lowerStmtsCFG bId cont false ρ supply nextB lastVal hasVal loop rest =
        some L →
      ∀ (fuel : Nat) (henv henv' : HEnv) (acc out : HFlow) (id : HIR.Id),
      runHIRStmts fuel henv rest acc = (out, henv') →
      id ∉ assignedIds rest →
      lookupHEnv henv' id = lookupHEnv henv id)
    (bId : MIR.BlockId) (cont : Option MIR.BlockId)
    (ρ : List (HIR.Id × ValId)) (supply nextB : Nat) (lastVal : ValId)
    (hasVal : Bool) (loop : Option LoopInfo) (info : LoopInfo) (L : Lowered)
    (hlo : loop = some info)
    (h : lowerStmtsCFG bId cont false ρ supply nextB lastVal hasVal loop
      (.ifStmt c th el :: rest) = some L)
    (fuel : Nat) (henv henv' : HEnv) (acc out : HFlow) (id : HIR.Id)
    (hrun : runHIRStmts fuel henv (.ifStmt c th el :: rest) acc = (out, henv'))
    (hnid : id ∉ assignedIds (.ifStmt c th el :: rest)) :
    lookupHEnv henv' id = lookupHEnv henv id := by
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
                  cases hr : lowerStmtsCFG (nextB + 2) cont false ρ
                      (le.supply + 1) le.next le.supply true loop rest with
                  | none => rw [hr] at h; simp at h
                  | some lr =>
                      rw [hr] at h
                      simp only [assignedIds, List.mem_append,
                        not_or] at hnid
                      obtain ⟨⟨hnt, hnel⟩, hnrest⟩ := hnid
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
                                        have h1 := runHIRStmts_arm_lookup
                                          budget hath _ _ _ _ _ id har
                                        have h2 := ih (nextB + 2) cont ρ
                                          (le.supply + 1) le.next le.supply
                                          true loop info lr hlo hr _ _ _ _ _ _
                                          hrun hnrest
                                        rw [h2, h1]
                                    | broke =>
                                        simp only [] at hrun
                                        cases hrun
                                        exact runHIRStmts_arm_lookup budget
                                          hath _ _ _ _ _ _ har
                                    | continued =>
                                        simp only [] at hrun
                                        cases hrun
                                        exact runHIRStmts_arm_lookup budget
                                          hath _ _ _ _ _ _ har
                                    | returned e =>
                                        simp only [] at hrun
                                        cases hrun
                                        exact runHIRStmts_arm_lookup budget
                                          hath _ _ _ _ _ _ har
                                    | stuck =>
                                        simp only [] at hrun
                                        cases hrun
                                        exact runHIRStmts_arm_lookup budget
                                          hath _ _ _ _ _ _ har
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
                                        have h1 := runHIRStmts_arm_lookup
                                          budget hael _ _ _ _ _ id har
                                        have h2 := ih (nextB + 2) cont ρ
                                          (le.supply + 1) le.next le.supply
                                          true loop info lr hlo hr _ _ _ _ _ _
                                          hrun hnrest
                                        rw [h2, h1]
                                    | broke =>
                                        simp only [] at hrun
                                        cases hrun
                                        exact runHIRStmts_arm_lookup budget
                                          hael _ _ _ _ _ _ har
                                    | continued =>
                                        simp only [] at hrun
                                        cases hrun
                                        exact runHIRStmts_arm_lookup budget
                                          hael _ _ _ _ _ _ har
                                    | returned e =>
                                        simp only [] at hrun
                                        cases hrun
                                        exact runHIRStmts_arm_lookup budget
                                          hael _ _ _ _ _ _ har
                                    | stuck =>
                                        simp only [] at hrun
                                        cases hrun
                                        exact runHIRStmts_arm_lookup budget
                                          hael _ _ _ _ _ _ har
                              · cases hrun
                                rfl
set_option linter.unusedVariables false in
theorem loopBody_lookup_ifStmtBreak (budget : Nat)
    (c : HIR.Expr) (th el rest : List HIR.Stmt)
    (hstr : IsStraight c) (hlt : SLWeight c < budget)
    (hath : ArmStmts budget th) (hael : ArmStmts budget el)
    (hrs : LoopStmts budget rest) (harm : ArmStmts budget rest)
    (ih : ∀ (bId : MIR.BlockId) (cont : Option MIR.BlockId)
      (ρ : List (HIR.Id × ValId)) (supply nextB : Nat) (lastVal : ValId)
      (hasVal : Bool) (loop : Option LoopInfo) (info : LoopInfo) (L : Lowered),
      loop = some info →
      lowerStmtsCFG bId cont false ρ supply nextB lastVal hasVal loop rest =
        some L →
      ∀ (fuel : Nat) (henv henv' : HEnv) (acc out : HFlow) (id : HIR.Id),
      runHIRStmts fuel henv rest acc = (out, henv') →
      id ∉ assignedIds rest →
      lookupHEnv henv' id = lookupHEnv henv id)
    (bId : MIR.BlockId) (cont : Option MIR.BlockId)
    (ρ : List (HIR.Id × ValId)) (supply nextB : Nat) (lastVal : ValId)
    (hasVal : Bool) (loop : Option LoopInfo) (info : LoopInfo) (L : Lowered)
    (hlo : loop = some info)
    (h : lowerStmtsCFG bId cont false ρ supply nextB lastVal hasVal loop
      (.ifStmt c th el :: rest) = some L)
    (fuel : Nat) (henv henv' : HEnv) (acc out : HFlow) (id : HIR.Id)
    (hrun : runHIRStmts fuel henv (.ifStmt c th el :: rest) acc = (out, henv'))
    (hnid : id ∉ assignedIds (.ifStmt c th el :: rest)) :
    lookupHEnv henv' id = lookupHEnv henv id := by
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
                  cases hr : lowerStmtsCFG (nextB + 2) cont false ρ
                      (le.supply + 1) le.next le.supply true loop rest with
                  | none => rw [hr] at h; simp at h
                  | some lr =>
                      rw [hr] at h
                      simp only [assignedIds, List.mem_append,
                        not_or] at hnid
                      obtain ⟨⟨hnt, hnel⟩, hnrest⟩ := hnid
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
                                        have h1 := runHIRStmts_arm_lookup
                                          budget hath _ _ _ _ _ id har
                                        have h2 := ih (nextB + 2) cont ρ
                                          (le.supply + 1) le.next le.supply
                                          true loop info lr hlo hr _ _ _ _ _ _
                                          hrun hnrest
                                        rw [h2, h1]
                                    | broke =>
                                        simp only [] at hrun
                                        cases hrun
                                        exact runHIRStmts_arm_lookup budget
                                          hath _ _ _ _ _ _ har
                                    | continued =>
                                        simp only [] at hrun
                                        cases hrun
                                        exact runHIRStmts_arm_lookup budget
                                          hath _ _ _ _ _ _ har
                                    | returned e =>
                                        simp only [] at hrun
                                        cases hrun
                                        exact runHIRStmts_arm_lookup budget
                                          hath _ _ _ _ _ _ har
                                    | stuck =>
                                        simp only [] at hrun
                                        cases hrun
                                        exact runHIRStmts_arm_lookup budget
                                          hath _ _ _ _ _ _ har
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
                                        have h1 := runHIRStmts_arm_lookup
                                          budget hael _ _ _ _ _ id har
                                        have h2 := ih (nextB + 2) cont ρ
                                          (le.supply + 1) le.next le.supply
                                          true loop info lr hlo hr _ _ _ _ _ _
                                          hrun hnrest
                                        rw [h2, h1]
                                    | broke =>
                                        simp only [] at hrun
                                        cases hrun
                                        exact runHIRStmts_arm_lookup budget
                                          hael _ _ _ _ _ _ har
                                    | continued =>
                                        simp only [] at hrun
                                        cases hrun
                                        exact runHIRStmts_arm_lookup budget
                                          hael _ _ _ _ _ _ har
                                    | returned e =>
                                        simp only [] at hrun
                                        cases hrun
                                        exact runHIRStmts_arm_lookup budget
                                          hael _ _ _ _ _ _ har
                                    | stuck =>
                                        simp only [] at hrun
                                        cases hrun
                                        exact runHIRStmts_arm_lookup budget
                                          hael _ _ _ _ _ _ har
                              · cases hrun
                                rfl
set_option linter.unusedVariables false in
theorem loopBody_lookup_returnStmt (budget : Nat)
    (e : HIR.Expr) (rest : List HIR.Stmt)
    (hstr : IsStraight e) (hlt : SLWeight e < budget)
    (bId : MIR.BlockId) (cont : Option MIR.BlockId)
    (ρ : List (HIR.Id × ValId)) (supply nextB : Nat) (lastVal : ValId)
    (hasVal : Bool) (loop : Option LoopInfo) (info : LoopInfo) (L : Lowered)
    (hlo : loop = some info)
    (h : lowerStmtsCFG bId cont false ρ supply nextB lastVal hasVal loop
      (.returnStmt e :: rest) = some L)
    (fuel : Nat) (henv henv' : HEnv) (acc out : HFlow) (id : HIR.Id)
    (hrun : runHIRStmts fuel henv (.returnStmt e :: rest) acc = (out, henv'))
    (hnid : id ∉ assignedIds (.returnStmt e :: rest)) :
    lookupHEnv henv' id = lookupHEnv henv id := by
      simp only [lowerStmtsCFG] at h
      cases he : lowerExpr ρ supply e with
      | none => rw [he] at h; simp at h
      | some p =>
          obtain ⟨v, ie, s1⟩ := p
          rw [he] at h
          simp only [] at h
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
              | some w =>
                  rw [hev] at hrun
                  simp only [] at hrun
                  cases hrun
                  rfl
set_option linter.unusedVariables false in
theorem loopBody_lookup_breakStmt (budget : Nat)
    (rest : List HIR.Stmt) (hrs : LoopStmts budget rest)
    (bId : MIR.BlockId) (cont : Option MIR.BlockId)
    (ρ : List (HIR.Id × ValId)) (supply nextB : Nat) (lastVal : ValId)
    (hasVal : Bool) (loop : Option LoopInfo) (info : LoopInfo) (L : Lowered)
    (hlo : loop = some info)
    (h : lowerStmtsCFG bId cont false ρ supply nextB lastVal hasVal loop
      (.break :: rest) = some L)
    (fuel : Nat) (henv henv' : HEnv) (acc out : HFlow) (id : HIR.Id)
    (hrun : runHIRStmts fuel henv (.break :: rest) acc = (out, henv'))
    (hnid : id ∉ assignedIds (.break :: rest)) :
    lookupHEnv henv' id = lookupHEnv henv id := by
      cases fuel with
      | zero =>
          rw [runHIRStmts_zero] at hrun
          cases hrun
          rfl
      | succ fh =>
          simp only [runHIRStmts] at hrun
          cases hrun
          rfl
end LoopBodyLookupAux
end Morph.HIRToMIRCorrect
