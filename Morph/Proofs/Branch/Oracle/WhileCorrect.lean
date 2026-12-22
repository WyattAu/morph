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

/-!
# Stage C oracle facts: `runHIRWhile` cases, lookup preservation, eval literals

Sixth proof leaf out of the `HIRToMIRBranch` monolith: the interpreter-side
facts the bind-arm and spine workers cite — `runHIRWhile_value_unit`,
`runHIRWhile_outcome`, `whileLoop_correct_fresh`, `lowerCond_exec_agree`,
the `runHIRWhile_succ_*` cases, `dedupIds_mem`, `mergeIds_agree`,
`mkCarried_lookup_ne` / `mkCarried_mem_lookup`, `runHIRStmts_arm_lookup`,
the `evalHIR_straight_varfree_lit` / `evalHIR_list_lit` mutual pair, and
the `runHIRStmts_arm_lookup_diff` / `bindArm_lookup_diff` /
`bindArm_binds_lit` family (moved verbatim).
-/

namespace Morph.HIRToMIRCorrect

open Morph.Core
open Morph.HIRToMIR
open Morph.MIR
open Morph.Frontend.HIREval
open Morph.Frontend.HIRInterp

/-- A `while` loop's value outcome is always the unit literal: `break` exits
as completed and a `false` condition ends the loop, both yielding unit. By
induction on fuel. -/
theorem runHIRWhile_value_unit (fuel : Nat) (henv : HEnv) (c : HIR.Expr)
    (body : List HIR.Stmt) (v : HIR.Expr) (env' : HEnv) :
    runHIRWhile fuel henv c body = ((.value v), env') → v = .lit .unit := by
  induction fuel generalizing henv with
  | zero =>
      intro hcon
      have hz : runHIRWhile 0 henv c body = (.stuck, henv) := rfl
      rw [hz] at hcon
      simp at hcon
  | succ fh ih =>
      intro hcon
      simp only [runHIRWhile] at hcon
      cases hev : evalHIR 256 henv c with
      | none => rw [hev] at hcon; simp at hcon
      | some r =>
          rw [hev] at hcon
          cases r with
          | lit w =>
              cases w with
              | bool b =>
                  cases b with
                  | true =>
                      simp only [] at hcon
                      cases hb : runHIRStmts fh henv body
                          (.value (.lit .unit)) with
                      | mk res env'' =>
                          rw [hb] at hcon
                          cases res with
                          | value u =>
                              simp only [] at hcon
                              exact ih env'' hcon
                          | returned e =>
                              simp only [] at hcon
                              simp at hcon
                          | broke =>
                              simp only [] at hcon
                              exact (HFlow.value.inj
                                (congrArg Prod.fst hcon)).symm
                          | continued =>
                              simp only [] at hcon
                              exact ih env'' hcon
                          | stuck =>
                              simp only [] at hcon
                              simp at hcon
                  | false =>
                      simp only [] at hcon
                      exact (HFlow.value.inj
                        (congrArg Prod.fst hcon)).symm
              | _ =>
                  simp only [] at hcon
                  simp at hcon
          | _ =>
              simp only [] at hcon
              simp at hcon

/-- A `while` loop never leaks `break`/`continue`: `break` exits as a unit
value and `continue` recurses. By induction on fuel, generalizing the outcome
so the recursive cases reuse the hypothesis directly. -/
theorem runHIRWhile_outcome (fuel : Nat) (henv : HEnv) (c : HIR.Expr)
    (body : List HIR.Stmt) (res : HFlow) (env' : HEnv) :
    runHIRWhile fuel henv c body = (res, env') →
    res ≠ .broke ∧ res ≠ .continued := by
  induction fuel generalizing henv res env' with
  | zero =>
      intro hcon
      have hz : runHIRWhile 0 henv c body = (.stuck, henv) := rfl
      rw [hz] at hcon
      have hr : res = .stuck := (congrArg Prod.fst hcon).symm
      subst hr
      exact ⟨by simp, by simp⟩
  | succ fh ih =>
      intro hcon
      simp only [runHIRWhile] at hcon
      cases hev : evalHIR 256 henv c with
      | none =>
          rw [hev] at hcon
          simp only [] at hcon
          have hr : res = .stuck := (congrArg Prod.fst hcon).symm
          subst hr
          exact ⟨by simp, by simp⟩
      | some r =>
          rw [hev] at hcon
          cases r with
          | lit w =>
              cases w with
              | bool b =>
                  cases b with
                  | true =>
                      simp only [] at hcon
                      cases hb : runHIRStmts fh henv body
                          (.value (.lit .unit)) with
                      | mk res' env'' =>
                          rw [hb] at hcon
                          cases res' with
                          | value u =>
                              simp only [] at hcon
                              exact ih env'' res env' hcon
                          | returned e =>
                              simp only [] at hcon
                              have hr : res = .returned e :=
                                (congrArg Prod.fst hcon).symm
                              subst hr
                              exact ⟨by simp, by simp⟩
                          | broke =>
                              simp only [] at hcon
                              have hr : res = .value (.lit .unit) :=
                                (congrArg Prod.fst hcon).symm
                              subst hr
                              exact ⟨by simp, by simp⟩
                          | continued =>
                              simp only [] at hcon
                              exact ih env'' res env' hcon
                          | stuck =>
                              simp only [] at hcon
                              have hr : res = .stuck :=
                                (congrArg Prod.fst hcon).symm
                              subst hr
                              exact ⟨by simp, by simp⟩
                  | false =>
                      simp only [] at hcon
                      have hr : res = .value (.lit .unit) :=
                        (congrArg Prod.fst hcon).symm
                      subst hr
                      exact ⟨by simp, by simp⟩
              | _ =>
                  simp only [] at hcon
                  have hr : res = .stuck :=
                    (congrArg Prod.fst hcon).symm
                  subst hr
                  exact ⟨by simp, by simp⟩
          | _ =>
              simp only [] at hcon
              have hr : res = .stuck := (congrArg Prod.fst hcon).symm
              subst hr
              exact ⟨by simp, by simp⟩

/-- The freshness conjunct of `whileLoop_correct`, proved outright (C7-core,
piece 1 glue): the body lowering runs under the carried env `ρb`, so
`loopBody_fresh` plus the `mkCarried` growth fact yields `FreshAbove lb.ρ
(lb.supply + 1)`. The three `whileLoop_correct` use-sites take `hfrX` from
the deferred theorem; this is its proof. -/
theorem whileLoop_correct_fresh (budget : Nat)
    (bId nextB : MIR.BlockId) (ρ : List (HIR.Id × ValId)) (supply : Nat)
    (c : HIR.Expr) (body rest : List HIR.Stmt)
    (carried : List (HIR.Id × ValId)) (sA : Nat) (ρb : List (HIR.Id × ValId))
    (vc : ValId) (ic : List MIR.Instr) (s1 : Nat)
    (lb lr : Lowered) (phis : List MIR.Instr)
    (hmk : mkCarried ρ supply
        ((dedupIds (assignedIds body)).filterMap
          (fun id => (rhoLookup ρ id).map (fun _ => id))) =
        some (carried, sA, ρb))
    (hcond : lowerExpr ρb sA c = some (vc, ic, s1))
    (hbody : lowerStmtsCFG (nextB + 2) (some nextB) false ρb (s1 + 1)
        (nextB + 3) s1 true (some ⟨nextB, nextB + 1, carried⟩) body = some lb)
    (_hrest : lowerStmtsCFG (nextB + 1) none false ρb (lb.supply + 1) lb.next
        lb.supply true none rest = some lr)
    (_hphis : mkHeaderPhis ρ bId carried
        ((lb.blocks.getLast?.map fun b => b.id).getD (nextB + 2)) lb.ρ
        (lb.blocks.filterMap (fun b =>
          match b.terminator with
          | .goto t =>
              if t == nextB &&
                  b.id != (lb.blocks.getLast?.map fun b => b.id).getD
                    (nextB + 2) then
                some b.id
              else none
          | _ => none)) = some phis)
    (hloop : LoopStmts budget body) (_hrestP : BranchStmts budget rest)
    (_hstr : IsStraight c) (_hlt : SLWeight c < budget)
    (hfresh : FreshAbove ρ supply) :
    FreshAbove ρb (lb.supply + 1) := by
  have hfrb : FreshAbove ρb sA := (mkCarried_growth_fresh hfresh hmk).2
  have hsA : sA ≤ s1 := lower_mono.1 _ _ _ _ _ _ hcond
  have hgrow : s1 + 1 ≤ lb.supply :=
    (lowerStmtsCFG_loopBody_inv budget _ _ _ _ _ _ _ _ _ _ hbody hloop).2.1
  exact FreshAbove.mono ρb sA (lb.supply + 1) (by omega) hfrb

/-- Condition instructions execute to the oracle's value (C7-core, piece 2a):
`lowerExpr` code is phi-free (`lower_isPure`/`IsPure_not_phi`), so the
program- and edge-aware executor agrees with the straight-line one
(`execInstrsFullFromIn_of_noPhi`), and `lower_total.1` says that run stores
the evaluated literal at the result register. The main induction cites this
for every header visit; re-establishing `RelEnv` under the carried env is
piece 4 (header-phi chaining), not here. -/
theorem lowerCond_exec_agree (budget : Nat)
    (ρb : List (HIR.Id × ValId)) (sA : Nat) (c : HIR.Expr)
    (vc : ValId) (ic : List MIR.Instr) (s1 : Nat)
    (hcond : lowerExpr ρb sA c = some (vc, ic, s1))
    (hstr : IsStraight c) (_hlt : SLWeight c < budget)
    (hfresh : FreshAbove ρb sA)
    (henv : HEnv) (fenv : FullEnv)
    (hrel : RelEnv henv ρb fenv.env)
    (prog : Program) (prev : Option MIR.BlockId)
    (r : HIR.Expr) (heval : evalHIR 256 henv c = some r) :
    ∃ w, r = .lit w ∧
      ∃ fenv', execInstrsFullFromIn prog prev fenv ic = some fenv' ∧
        fenv'.store = fenv.store ∧ fenv'.env vc = some w := by
  obtain ⟨⟨w, hrw⟩, fenv', hexec, hstore, w', hrw', hreg⟩ :=
    lower_total.1 _ _ _ _ _ _ hcond hstr hfresh _ _ hrel _ _ heval
  have hww : w = w' := HIR.Expr.lit.inj (hrw.symm.trans hrw')
  have hnp : ∀ dst pred src, .phi dst pred src ∉ ic := by
    intro d p s hm
    exact IsPure_not_phi (lower_isPure.1 _ _ _ _ _ _ hcond _ hm) d p s rfl
  refine ⟨w, hrw, fenv', ?_, hstore, hww ▸ hreg⟩
  rw [execInstrsFullFromIn_of_noPhi prog prev fenv _ hnp]
  exact hexec

/-- Triage for the C7 soundness obstruction below: a register mapping whose
id is unbound in the HIR env refutes `RelEnv` for every MIR env. -/
theorem RelEnv_of_lookup_none {henv : HEnv} {ρ : List (HIR.Id × ValId)}
    {fenv : Morph.MIR.Env} {id : HIR.Id} {u : ValId}
    (hρ : rhoLookup ρ id = some u) (hnone : lookupHEnv henv id = none) :
    ¬ RelEnv henv ρ fenv := by
  intro hrel
  obtain ⟨w, hw, _⟩ := hrel id u hρ
  simp [hnone] at hw

/-- C7 fragment fix pin (was: soundness obstruction for `whileLoop_correct`).
`varDecl` under `loop = some` is refused by `lowerStmtsCFG`, so a loop body
declaring a fresh variable no longer lowers at all: the old refutation
(`while false { varDecl x … }` exiting with `lb.ρ ∋ (x, _)` while `x` is
unbound in `henv`) is unstatable, since its `= some lb` hypothesis is now
`False` by computation. `RelEnv_of_lookup_none` above stays as the triage
lemma pinning why the old behavior was unsound. -/
example : lowerStmtsCFG 2 (some 0) false ([] : List (HIR.Id × ValId)) 1 3 0
    true (some ⟨0, 1, []⟩)
    [.varDecl ⟨0, "x"⟩ Typ.intType (.lit (.int 1))] = none := by
  simp

/-! ## Oracle-side while cases (C7-core, piece 0)

The induction inside `whileLoop_correct` splits on the oracle's fuel and on
the condition/body outcomes. These helpers prove those splits against the
oracle alone, so the main proof cites them instead of redoing the unfolding:
at fuel 0 the loop is stuck (both conclusions vacuous); at `fh + 1` a false
condition exits with unit, a `broke` body exits with unit,
`continued`/value bodies recurse, and `returned`/`stuck` bodies, a failed
condition, and a non-boolean condition all propagate as stuck. -/
theorem runHIRWhile_zero_eq (henv : HEnv) (c : HIR.Expr)
    (body : List HIR.Stmt) :
    runHIRWhile 0 henv c body = (.stuck, henv) := rfl

/-- At fuel 0 the loop is stuck, so both of `whileLoop_correct`'s conclusions
hold vacuously for any `P`/`Q`. -/
theorem whileLoop_zero_vac {P : Prop} {Q : HIR.Expr → Prop}
    {henv : HEnv} {c : HIR.Expr} {body : List HIR.Stmt}
    {res : HFlow} {env' : HEnv}
    (hrun : runHIRWhile 0 henv c body = (res, env')) :
    ((res = .value (.lit .unit)) → P) ∧ (∀ e, res = .returned e → Q e) := by
  rw [runHIRWhile_zero_eq] at hrun
  cases hrun
  exact ⟨fun h => False.elim (HFlow.noConfusion h),
    fun e h => False.elim (HFlow.noConfusion h)⟩

/-- One oracle step with a false condition exits immediately with unit. -/
theorem runHIRWhile_succ_false {fh : Nat} {henv : HEnv} {c : HIR.Expr}
    {body : List HIR.Stmt}
    (hcond : evalHIR 256 henv c = some (.lit (.bool false))) :
    runHIRWhile (fh + 1) henv c body = (.value (.lit .unit), henv) := by
  simp only [runHIRWhile, hcond]

/-- Zero-trip pin (Loop 183 probe, HIR side): a loop whose condition is false
on entry exits with unit and the environment untouched, so the pre-loop
binding (`x = 5` in `x = 5; while (x < 2) { x = x + 1 }; x`) survives zero
trips on the oracle side. The MIR side — `rest` lowered under the body-entry
env `ρb` — is what `whileLoop_correct` must now match. -/
example (henv : HEnv) (body : List HIR.Stmt) (fh : Nat) :
    runHIRWhile (fh + 1) henv (.lit (.bool false)) body =
      (.value (.lit .unit), henv) :=
  runHIRWhile_succ_false rfl

/-- One oracle step with a true condition and a `broke` body exits with unit. -/
theorem runHIRWhile_succ_true_broke {fh : Nat} {henv : HEnv} {c : HIR.Expr}
    {body : List HIR.Stmt} {envB : HEnv}
    (hcond : evalHIR 256 henv c = some (.lit (.bool true)))
    (hbody : runHIRStmts fh henv body (.value (.lit .unit)) = (.broke, envB)) :
    runHIRWhile (fh + 1) henv c body = (.value (.lit .unit), envB) := by
  simp only [runHIRWhile, hcond, hbody]

/-- `continued` bodies recurse into the next iteration. -/
theorem runHIRWhile_succ_true_cont {fh : Nat} {henv : HEnv} {c : HIR.Expr}
    {body : List HIR.Stmt} {envB : HEnv}
    (hcond : evalHIR 256 henv c = some (.lit (.bool true)))
    (hbody : runHIRStmts fh henv body (.value (.lit .unit)) =
      (.continued, envB)) :
    runHIRWhile (fh + 1) henv c body = runHIRWhile fh envB c body := by
  simp only [runHIRWhile, hcond, hbody]

/-- Value bodies (e.g. an empty body, or `continue`-free fall-through) recurse
into the next iteration with the body's final environment. -/
theorem runHIRWhile_succ_true_value {fh : Nat} {henv : HEnv} {c : HIR.Expr}
    {body : List HIR.Stmt} {u : HIR.Expr} {envB : HEnv}
    (hcond : evalHIR 256 henv c = some (.lit (.bool true)))
    (hbody : runHIRStmts fh henv body (.value (.lit .unit)) = (.value u, envB)) :
    runHIRWhile (fh + 1) henv c body = runHIRWhile fh envB c body := by
  simp only [runHIRWhile, hcond, hbody]

/-- `returned` bodies propagate out of the loop. -/
theorem runHIRWhile_succ_true_ret {fh : Nat} {henv : HEnv} {c : HIR.Expr}
    {body : List HIR.Stmt} {e : HIR.Expr} {envB : HEnv}
    (hcond : evalHIR 256 henv c = some (.lit (.bool true)))
    (hbody : runHIRStmts fh henv body (.value (.lit .unit)) =
      (.returned e, envB)) :
    runHIRWhile (fh + 1) henv c body = (.returned e, envB) := by
  simp only [runHIRWhile, hcond, hbody]

/-- `stuck` bodies propagate out of the loop. -/
theorem runHIRWhile_succ_true_stuck {fh : Nat} {henv : HEnv} {c : HIR.Expr}
    {body : List HIR.Stmt} {envB : HEnv}
    (hcond : evalHIR 256 henv c = some (.lit (.bool true)))
    (hbody : runHIRStmts fh henv body (.value (.lit .unit)) = (.stuck, envB)) :
    runHIRWhile (fh + 1) henv c body = (.stuck, envB) := by
  simp only [runHIRWhile, hcond, hbody]

/-- A failed condition evaluation stalls the loop. -/
theorem runHIRWhile_succ_cond_none {fh : Nat} {henv : HEnv} {c : HIR.Expr}
    {body : List HIR.Stmt}
    (hcond : evalHIR 256 henv c = none) :
    runHIRWhile (fh + 1) henv c body = (.stuck, henv) := by
  simp only [runHIRWhile, hcond]

/-! ## Loop-carried membership helpers (C7 spine pieces)

The re-entry argument classifies body-exit lookups: an id assigned in the
body resolves through its carried pair, otherwise its register is untouched.
These close over `mkCarried` and `dedupIds` alone. -/

/-- Derived `BEq` on `HIR.Id` is lawful (fields are `Nat`/`String`, both
lawful), so `List.contains` reflects membership. Needed for `dedupIds_mem`
below; `HIREval` notes the instance was missing, and the fact itself is what
`LawfulBEq` means, so providing it is sound. -/
instance : LawfulBEq HIR.Id where
  eq_of_beq := by
    intro a b h
    obtain ⟨i1, n1⟩ := a
    obtain ⟨i2, n2⟩ := b
    simp only [BEq.beq] at h
    obtain ⟨h1, h2⟩ := Bool.and_eq_true_iff.mp h
    have e1 : i1 = i2 := LawfulBEq.eq_of_beq h1
    have e2 : n1 = n2 := LawfulBEq.eq_of_beq h2
    simp [e1, e2]
  rfl := by
    intro a
    obtain ⟨i, n⟩ := a
    show ((i == i) && (n == n)) = true
    simp


end Morph.HIRToMIRCorrect
