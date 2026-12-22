/- Copyright 2024-2025 The Morph Project Authors
SPDX-License-Identifier: Apache-2.0
-/
import Morph.Proofs.Branch.LoopLookup.ControlLookup

/-! ## Carried (split from `LoopLookup`) -/

namespace Morph.HIRToMIRCorrect
open Morph.Core
open Morph.HIRToMIR
open Morph.MIR
open Morph.Frontend.HIREval
open Morph.Frontend.HIRInterp
section LoopBodyLookupAux

set_option linter.unusedVariables false in
theorem loopBody_lookup_continueStmt (budget : Nat)
    (rest : List HIR.Stmt) (hrs : LoopStmts budget rest)
    (bId : MIR.BlockId) (cont : Option MIR.BlockId)
    (ρ : List (HIR.Id × ValId)) (supply nextB : Nat) (lastVal : ValId)
    (hasVal : Bool) (loop : Option LoopInfo) (info : LoopInfo) (L : Lowered)
    (hlo : loop = some info)
    (h : lowerStmtsCFG bId cont false ρ supply nextB lastVal hasVal loop
      (.continue :: rest) = some L)
    (fuel : Nat) (henv henv' : HEnv) (acc out : HFlow) (id : HIR.Id)
    (hrun : runHIRStmts fuel henv (.continue :: rest) acc = (out, henv'))
    (hnid : id ∉ assignedIds (.continue :: rest)) :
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

/-- HIR preservation (spine L2): a loop-body run preserves every unassigned
id's lookup. Straight-line steps only evaluate; arms are lookup-preserving
(`runHIRStmts_arm_lookup`); `assign` touches only its own id
(`lookupHEnv_updateHEnv_ne`); `varDecl` under `loop = some` contradicts the
lowering hypothesis. The re-entry argument cites this for non-carried ids. -/
theorem runHIRStmts_loopBody_lookup (budget : Nat) (ss : List HIR.Stmt) :
    ∀ (_hss : LoopStmts budget ss) (bId : MIR.BlockId) (cont : Option MIR.BlockId)
      (ρ : List (HIR.Id × ValId)) (supply nextB : Nat) (lastVal : ValId)
      (hasVal : Bool) (loop : Option LoopInfo) (info : LoopInfo) (L : Lowered),
      loop = some info →
      lowerStmtsCFG bId cont false ρ supply nextB lastVal hasVal loop ss =
        some L →
      ∀ (fuel : Nat) (henv henv' : HEnv) (acc out : HFlow) (id : HIR.Id),
      runHIRStmts fuel henv ss acc = (out, henv') →
      id ∉ assignedIds ss →
      lookupHEnv henv' id = lookupHEnv henv id := by
  induction ss with
  | nil =>
      intro hss bId cont ρ supply nextB lastVal hasVal loop info L hlo h fuel
        henv henv' acc out id hrun hnid
      cases hss with
      | nil =>
          exact loopBody_lookup_nil budget bId cont ρ supply nextB lastVal
            hasVal loop info L hlo h fuel henv henv' acc out id hrun hnid
  | cons hd rest ih =>
      intro hss bId cont ρ supply nextB lastVal hasVal loop info L hlo h fuel
        henv henv' acc out id hrun hnid
      cases hss with
      | exprStmt e rest hstr hlt hrs =>
          exact loopBody_lookup_exprStmt budget e rest hstr hlt hrs (ih hrs)
            bId cont ρ supply nextB lastVal hasVal loop info L hlo h fuel henv
            henv' acc out id hrun hnid
      | varDecl id' τ init rest hstr hlt hloop hfree =>
          exact loopBody_lookup_varDecl budget id' τ init rest hstr hlt hloop
            hfree bId cont ρ supply nextB lastVal hasVal loop info L hlo h
            fuel henv henv' acc out id hrun hnid
      | assign id' e rest hstr hlt hrs hfree =>
          exact loopBody_lookup_assign budget id' e rest hstr hlt hrs hfree
            (ih hrs) bId cont ρ supply nextB lastVal hasVal loop info L hlo h
            fuel henv henv' acc out id hrun hnid
      | nop rest hrs =>
          exact loopBody_lookup_nop budget rest hrs (ih hrs) bId cont ρ
            supply nextB lastVal hasVal loop info L hlo h fuel henv henv' acc
            out id hrun hnid
      | ifStmt c th el rest hstr hlt hath hael hrs hno1 hno2 =>
          exact loopBody_lookup_ifStmt budget c th el rest hstr hlt hath hael
            hrs hno1 hno2 (ih hrs) bId cont ρ supply nextB lastVal hasVal loop
            info L hlo h fuel henv henv' acc out id hrun hnid
      | ifStmtBreak c th el rest hstr hlt hath hael hrs harm =>
          exact loopBody_lookup_ifStmtBreak budget c th el rest hstr hlt hath
            hael hrs harm (ih hrs) bId cont ρ supply nextB lastVal hasVal loop
            info L hlo h fuel henv henv' acc out id hrun hnid
      | returnStmt e rest hstr hlt =>
          exact loopBody_lookup_returnStmt budget e rest hstr hlt bId cont ρ
            supply nextB lastVal hasVal loop info L hlo h fuel henv henv' acc
            out id hrun hnid
      | breakStmt rest hrs =>
          exact loopBody_lookup_breakStmt budget rest hrs bId cont ρ supply
            nextB lastVal hasVal loop info L hlo h fuel henv henv' acc out id
            hrun hnid
      | continueStmt rest hrs =>
          exact loopBody_lookup_continueStmt budget rest hrs bId cont ρ supply
            nextB lastVal hasVal loop info L hlo h fuel henv henv' acc out id
            hrun hnid

/-- Loop-body classification (spine L1): an assigned id looked up in the
body-entry env resolves through its carried pair. If the id is missing from
the pre-loop env, `mkCarried_lookup` leaves only the carried case; if
present, it is in the filter input (`dedupIds_mem` plus the filterMap
witness), so `mkCarried_mem_lookup` applies and the two lookups agree
because `rhoLookup` is a function. -/
theorem loopBody_carried_of_assigned {ρ : List (HIR.Id × ValId)} {s : Nat}
    {body : List HIR.Stmt} {carried : List (HIR.Id × ValId)} {sA : Nat}
    {ρb : List (HIR.Id × ValId)}
    (hmk : mkCarried ρ s ((dedupIds (assignedIds body)).filterMap
      (fun j => (rhoLookup ρ j).map (fun _ => j))) = some (carried, sA, ρb))
    {id : HIR.Id} {u : ValId}
    (hlook : rhoLookup ρb id = some u)
    (hmem : id ∈ assignedIds body) :
    (id, u) ∈ carried := by
  cases hρ : rhoLookup ρ id with
  | none =>
      rcases mkCarried_lookup hmk hlook with ⟨i, rr, hmemc, rfl, rfl⟩ | hbase
      · exact hmemc
      · rw [hbase] at hρ; simp at hρ
  | some u₀ =>
      have hmemf : id ∈ (dedupIds (assignedIds body)).filterMap
          (fun j => (rhoLookup ρ j).map (fun _ => j)) := by
        apply List.mem_filterMap.mpr
        exact ⟨id, dedupIds_mem hmem, by rw [hρ]; rfl⟩
      obtain ⟨r, hrlook, hrmem⟩ := mkCarried_mem_lookup hmemf hmk
      have heq : r = u := Option.some.inj (hrlook.symm.trans hlook)
      rw [heq] at hrmem
      exact hrmem

/-- A non-boolean condition value stalls the loop. -/
theorem runHIRWhile_succ_cond_other {fh : Nat} {henv : HEnv} {c : HIR.Expr}
    {body : List HIR.Stmt} {v : HIR.Expr}
    (hcond : evalHIR 256 henv c = some v)
    (hne : ∀ b : Bool, v ≠ .lit (.bool b)) :
    runHIRWhile (fh + 1) henv c body = (.stuck, henv) := by
  simp only [runHIRWhile, hcond]
  split
  · rename_i heq
    rw [Option.some.injEq] at heq
    exact absurd heq (hne true)
  · rename_i heq
    rw [Option.some.injEq] at heq
    exact absurd heq (hne false)
  · rfl

/- Assigned bound ids are carried: `assignedIds` through `dedupIds`/`filterMap`
survives into `mkCarried`'s input list, so `mkCarried_mem_lookup` gives a
carried pair. Used to classify body-exit lookups (assigned ⇒ carried). -/
theorem loopBody_assigned_carried {ρ : List (HIR.Id × ValId)} {supply : Nat}
    {body : List HIR.Stmt} {carried : List (HIR.Id × ValId)} {sA : Nat}
    {ρb : List (HIR.Id × ValId)} {id : HIR.Id} {u : ValId}
    (hmk : mkCarried ρ supply
        ((dedupIds (assignedIds body)).filterMap
          (fun id => (rhoLookup ρ id).map (fun _ => id))) =
        some (carried, sA, ρb))
    (hass : id ∈ assignedIds body) (hlook : rhoLookup ρ id = some u) :
    ∃ r, (id, r) ∈ carried := by
  have hmemDedup : id ∈ dedupIds (assignedIds body) := dedupIds_mem hass
  have hmemFilt : id ∈ (dedupIds (assignedIds body)).filterMap
      (fun id => (rhoLookup ρ id).map (fun _ => id)) := by
    rw [List.mem_filterMap]
    exact ⟨id, hmemDedup, by simp [hlook]⟩
  obtain ⟨r, _, hmemC⟩ := mkCarried_mem_lookup hmemFilt hmk
  exact ⟨r, hmemC⟩

 /- Exit env binds every entry-bound id: `assign` rebinds through
`updAssoc` (still `some`), other constructors keep `ρ` or recurse with the
same entry. Used to feed `RelEnv` arrivals for carried ids. -/
theorem lowerStmtsCFG_loopBody_mem_preserv (budget : Nat) :
    ∀ (bId : MIR.BlockId) (contB : MIR.BlockId) (ρ : List (HIR.Id × ValId))
      (supply nextB : Nat) (lastVal : ValId) (loop : Option LoopInfo)
      (info : LoopInfo)
      (ss : List HIR.Stmt) (L : Lowered) (id : HIR.Id) (u : ValId),
      loop = some info →
      lowerStmtsCFG bId (some contB) false ρ supply nextB lastVal true loop ss =
        some L →
      LoopStmts budget ss →
      rhoLookup ρ id = some u →
      ∃ u', rhoLookup L.ρ id = some u' := by
  intro bId contB ρ supply nextB lastVal loop info ss L id u hloop h hss hentry
  induction ss generalizing bId contB ρ supply nextB lastVal loop info L id u with
  | nil =>
      cases hss with
      | nil =>
          simp only [lowerStmtsCFG.eq_def] at h
          obtain rfl := Option.some.inj h
          exact ⟨u, hentry⟩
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
                  show ∃ u', rhoLookup q.ρ id = some u'
                  exact ih _ _ _ _ _ _ _ _ _ _ _ hloop hr hrs hentry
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
                  show ∃ u', rhoLookup q.ρ id = some u'
                  by_cases heq : id = aid
                  · have hentry' : rhoLookup ρ aid = some u := by
                      rw [← heq]
                      exact hentry
                    have hupd : rhoLookup (updAssoc ρ aid v) id = some v := by
                      rw [heq, rhoLookup_updAssoc_id, hentry']
                      rfl
                    exact ih _ _ _ _ _ _ _ _ _ _ _ hloop hr hrs hupd
                  · have hne : rhoLookup (updAssoc ρ aid v) id = some u := by
                      rw [rhoLookup_updAssoc_ne (fun hh => heq hh.symm) ρ]
                      exact hentry
                    exact ih _ _ _ _ _ _ _ _ _ _ _ hloop hr hrs hne
      | nop rest hrs =>
          simp only [lowerStmtsCFG] at h
          cases hr : lowerStmtsCFG bId (some contB) false ρ supply nextB lastVal true loop rest with
          | none => rw [hr] at h; simp at h
          | some q =>
              rw [hr] at h
              obtain rfl := Option.some.inj h
              exact ih _ _ _ _ _ _ _ _ _ _ _ hloop hr hrs hentry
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
                          show ∃ u', rhoLookup lr.ρ id = some u'
                          exact ih _ _ _ _ _ _ _ _ _ _ _ hloop hr hrs hentry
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
                          show ∃ u', rhoLookup lr.ρ id = some u'
                          exact ih _ _ _ _ _ _ _ _ _ _ _ hloop hr hrs hentry
      | returnStmt e rest hstr _ =>
          simp only [lowerStmtsCFG] at h
          cases he : lowerExpr ρ supply e with
          | none => rw [he] at h; simp at h
          | some p =>
              obtain ⟨v, ie, s1⟩ := p
              rw [he] at h
              simp only [] at h
              obtain rfl := Option.some.inj h
              exact ⟨u, hentry⟩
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
                  exact ⟨u, hentry⟩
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
                  exact ⟨u, hentry⟩

end Morph.HIRToMIRCorrect
