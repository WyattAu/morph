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
import Morph.Proofs.Branch.Infra
import Morph.Proofs.Branch.ArmTotal
import Morph.Proofs.Branch.ArmBroke
import Morph.Proofs.Branch.ArmContinued
import Morph.Proofs.Branch.LoopBodyRun
import Morph.Proofs.Branch.Oracle
import Morph.Proofs.Branch.BindArm

/-!
# Stage C loop-body lookup preservation: the `LoopBodyLookupAux` section

Eighth proof leaf out of the `HIRToMIRBranch` monolith: the
`LoopBodyLookupAux` section (`loopBody_lookup_*` per-constructor lemmas)
plus its followers — `runHIRStmts_loopBody_lookup`,
`loopBody_carried_of_assigned`, `runHIRWhile_succ_cond_other`,
`loopBody_assigned_carried`, `lowerStmtsCFG_loopBody_mem_preserv`,
`mkCarried_mem_ids`, `isChain_peel`, `lowerStmtsCFG_loopBody_carriedExcl`,
and `lowerStmtsCFG_loopBody_rho_preserv` (moved verbatim). The spine
lemmas downstream cite this leaf.
-/

namespace Morph.HIRToMIRCorrect

open Morph.Core
open Morph.HIRToMIR
open Morph.MIR
open Morph.Frontend.HIREval
open Morph.Frontend.HIRInterp

section LoopBodyLookupAux

set_option linter.unusedVariables false in
theorem loopBody_lookup_nil (budget : Nat)
    (bId : MIR.BlockId) (cont : Option MIR.BlockId)
    (ρ : List (HIR.Id × ValId)) (supply nextB : Nat) (lastVal : ValId)
    (hasVal : Bool) (loop : Option LoopInfo) (info : LoopInfo) (L : Lowered)
    (hlo : loop = some info)
    (h : lowerStmtsCFG bId cont false ρ supply nextB lastVal hasVal loop
      [] = some L)
    (fuel : Nat) (henv henv' : HEnv) (acc out : HFlow) (id : HIR.Id)
    (hrun : runHIRStmts fuel henv [] acc = (out, henv'))
    (hnid : id ∉ assignedIds []) :
    lookupHEnv henv' id = lookupHEnv henv id := by
      cases fuel with
      | zero =>
          rw [runHIRStmts_zero] at hrun
          cases hrun
          rfl
      | succ fh =>
          rw [runHIRStmts_nil] at hrun
          cases hrun
          rfl
set_option linter.unusedVariables false in
theorem loopBody_lookup_exprStmt (budget : Nat)
    (e : HIR.Expr) (rest : List HIR.Stmt)
    (hstr : IsStraight e) (hlt : SLWeight e < budget)
    (hrs : LoopStmts budget rest)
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
      (.exprStmt e :: rest) = some L)
    (fuel : Nat) (henv henv' : HEnv) (acc out : HFlow) (id : HIR.Id)
    (hrun : runHIRStmts fuel henv (.exprStmt e :: rest) acc = (out, henv'))
    (hnid : id ∉ assignedIds (.exprStmt e :: rest)) :
    lookupHEnv henv' id = lookupHEnv henv id := by
      simp only [lowerStmtsCFG] at h
      cases he : lowerExpr ρ supply e with
      | none => rw [he] at h; simp at h
      | some p =>
          obtain ⟨v0, ie, s1⟩ := p
          rw [he] at h
          simp only [] at h
          cases hr : lowerStmtsCFG bId cont false ρ s1 nextB v0 true loop
              rest with
          | none => rw [hr] at h; simp at h
          | some Lr =>
              rw [hr] at h
              simp only [assignedIds] at hnid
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
                      exact ih bId cont ρ s1 nextB v0 true loop info Lr hlo
                        hr _ _ _ _ _ _ hrun hnid
set_option linter.unusedVariables false in
theorem loopBody_lookup_varDecl (budget : Nat)
    (id' : HIR.Id) (τ : Typ) (init : HIR.Expr) (rest : List HIR.Stmt)
    (hstr : IsStraight init) (hlt : SLWeight init < budget)
    (hloop : LoopStmts budget rest) (hfree : VarFree init)
    (bId : MIR.BlockId) (cont : Option MIR.BlockId)
    (ρ : List (HIR.Id × ValId)) (supply nextB : Nat) (lastVal : ValId)
    (hasVal : Bool) (loop : Option LoopInfo) (info : LoopInfo) (L : Lowered)
    (hlo : loop = some info)
    (h : lowerStmtsCFG bId cont false ρ supply nextB lastVal hasVal loop
      (.varDecl id' τ init :: rest) = some L)
    (fuel : Nat) (henv henv' : HEnv) (acc out : HFlow) (id : HIR.Id)
    (hrun : runHIRStmts fuel henv (.varDecl id' τ init :: rest) acc = (out, henv'))
    (hnid : id ∉ assignedIds (.varDecl id' τ init :: rest)) :
    lookupHEnv henv' id = lookupHEnv henv id := by
      subst hlo
      simp only [lowerStmtsCFG] at h
      simp at h
set_option linter.unusedVariables false in
theorem loopBody_lookup_assign (budget : Nat)
    (id' : HIR.Id) (e : HIR.Expr) (rest : List HIR.Stmt)
    (hstr : IsStraight e) (hlt : SLWeight e < budget)
    (hrs : LoopStmts budget rest) (hfree : VarFree e)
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
      (.assign id' e :: rest) = some L)
    (fuel : Nat) (henv henv' : HEnv) (acc out : HFlow) (id : HIR.Id)
    (hrun : runHIRStmts fuel henv (.assign id' e :: rest) acc = (out, henv'))
    (hnid : id ∉ assignedIds (.assign id' e :: rest)) :
    lookupHEnv henv' id = lookupHEnv henv id := by
      simp only [lowerStmtsCFG] at h
      cases he : lowerExpr ρ supply e with
      | none => rw [he] at h; simp at h
      | some p =>
          obtain ⟨v0, ie, s1⟩ := p
          rw [he] at h
          simp only [] at h
          cases hr : lowerStmtsCFG bId cont false (updAssoc ρ id' v0) s1
              nextB lastVal true loop rest with
          | none => rw [hr] at h; simp at h
          | some Lr =>
              rw [hr] at h
              simp only [assignedIds, List.mem_cons, not_or] at hnid
              obtain ⟨hne, hnid'⟩ := hnid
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
                      have htail := ih bId cont (updAssoc ρ id' v0) s1 nextB
                        lastVal true loop info Lr hlo hr _ _ _ _ _ _ hrun hnid'
                      rw [htail]
                      exact lookupHEnv_updateHEnv_ne (fun hh => hne hh.symm)
set_option linter.unusedVariables false in
theorem loopBody_lookup_nop (budget : Nat)
    (rest : List HIR.Stmt) (hrs : LoopStmts budget rest)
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
      (.nop :: rest) = some L)
    (fuel : Nat) (henv henv' : HEnv) (acc out : HFlow) (id : HIR.Id)
    (hrun : runHIRStmts fuel henv (.nop :: rest) acc = (out, henv'))
    (hnid : id ∉ assignedIds (.nop :: rest)) :
    lookupHEnv henv' id = lookupHEnv henv id := by
      simp only [lowerStmtsCFG] at h
      simp only [assignedIds] at hnid
      cases hr : lowerStmtsCFG bId cont false ρ supply nextB lastVal hasVal
          loop rest with
      | none => rw [hr] at h; simp at h
      | some Lr =>
          rw [hr] at h
          cases fuel with
          | zero =>
              rw [runHIRStmts_zero] at hrun
              cases hrun
              rfl
          | succ fh =>
              simp only [runHIRStmts] at hrun
              exact ih bId cont ρ supply nextB lastVal hasVal loop info Lr
                hlo hr _ _ _ _ _ _ hrun hnid
end LoopBodyLookupAux
end Morph.HIRToMIRCorrect
