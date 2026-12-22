/- Copyright 2024-2025 The Morph Project Authors
SPDX-License-Identifier: Apache-2.0
-/
import Morph.Proofs.Branch.Infra.JoinPrefix

/-! ## JoinPrefixExec (split from `Infra`) -/

namespace Morph.HIRToMIRCorrect

open Morph.Core
open Morph.HIRToMIR
open Morph.MIR
open Morph.Frontend.HIREval
open Morph.Frontend.HIRInterp

/-- Else-side full join prefix (C2c mirror): the value-phi pair misses then
hits from `predE`, then the merge tail runs via `mkMergePhis_execE`. Same
conclusion shape as `joinPrefix_exec` with else-arm roles. -/
theorem joinPrefix_execE (prog : Program)
    {ρ ltρ leρ : List (HIR.Id × ValId)} {s : Nat}
    {predT predE : MIR.BlockId} {p : MIR.BlockId}
    {vm vT vE : ValId} {wv : Value}
    {mphis : List Instr} {s2 : Nat} {ρm : List (HIR.Id × ValId)}
    (hmk : mkMergePhis ρ ltρ leρ s predT predE (mergeIds ρ ltρ leρ) =
      some (mphis, s2, ρm))
    {fenvT : FullEnv}
    (hT : predT ≠ p) (hE : predE = p)
    (hvalE : fenvT.env vE = some wv)
    (hvals : ∀ id ∈ mergeIds ρ ltρ leρ, ∀ srcE : ValId,
      rhoLookup leρ id = some srcE → ∃ w, fenvT.env srcE = some w)
    (hfreshE : ∀ id srcE, id ∈ mergeIds ρ ltρ leρ →
      rhoLookup leρ id = some srcE → srcE < s)
    (hne : ∀ id srcE, id ∈ mergeIds ρ ltρ leρ →
      rhoLookup leρ id = some srcE → srcE ≠ vm)
    (hvm : vm < s) :
    ∃ fenv', execInstrsFullFromIn prog (some p) fenvT
        ([MIR.Instr.phi vm predT vT, MIR.Instr.phi vm predE vE] ++ mphis) =
        some fenv' ∧
      fenv'.env vm = some wv ∧
      (∀ id r, id ∈ mergeIds ρ ltρ leρ → rhoLookup ρm id = some r →
        ∀ srcE w, rhoLookup leρ id = some srcE → fenvT.env srcE = some w →
        fenv'.env r = some w) ∧
      (∀ r', (r' < s ∨ s2 ≤ r') → r' ≠ vm →
        fenv'.env r' = fenvT.env r') := by
  have hexec_head : execInstrsFullFromIn prog (some p) fenvT
      ([MIR.Instr.phi vm predT vT, MIR.Instr.phi vm predE vE] ++ mphis) =
      execInstrsFullFromIn prog (some p)
        ⟨fenvT.env.update vm wv, fenvT.store⟩ mphis := by
    simp only [List.cons_append, List.nil_append]
    rw [execInstrsFullFromIn_eq, execInstrsFullFromIn_eq,
      execInstrsFullFrom_phi_miss _ _ _ _ _ _ hT,
      execInstrsFullFrom_phi_hit _ _ _ _ _ _ hE, hvalE]
  have hvals1 : ∀ id ∈ mergeIds ρ ltρ leρ, ∀ srcE : ValId,
      rhoLookup leρ id = some srcE →
      ∃ w, (fenvT.env.update vm wv) srcE = some w := by
    intro id hmem srcE hlook
    obtain ⟨w, hw⟩ := hvals id hmem srcE hlook
    have hne' : srcE ≠ vm := hne id srcE hmem hlook
    exact ⟨w, by simp [Env.update, hne', hw]⟩
  obtain ⟨fenv', hexec_tail, hvals_tail, hframe_tail⟩ :=
    mkMergePhis_execE prog (fenv := ⟨fenvT.env.update vm wv, fenvT.store⟩)
      hmk (p := p) hT hE hvals1 hfreshE
  refine ⟨fenv', by rw [hexec_head]; exact hexec_tail, ?_, ?_, ?_⟩
  · have h1 : fenv'.env vm = (fenvT.env.update vm wv) vm :=
      hframe_tail vm (Or.inl hvm)
    simpa [Env.update] using h1
  · intro id r hmem hlook srcE w hlookE hwE
    have hne' : srcE ≠ vm := hne id srcE hmem hlookE
    have hw1 : (fenvT.env.update vm wv) srcE = some w := by
      simp [Env.update, hne', hwE]
    exact hvals_tail id r hmem hlook srcE w hlookE hw1
  · intro r' hr hne'
    have h1 : fenv'.env r' = (fenvT.env.update vm wv) r' :=
      hframe_tail r' hr
    rw [h1]
    simp [Env.update, hne']

/- Assembly membership lifts (`if_asm_mem_*`: by-part membership plus the
arrival-label lifts) live in `Morph.Proofs.Branch.Assembly`. Workers feed
them to `hsub`/`findBlock_of_nodup_mem` without re-counting the append
nesting at every call site. -/


/-- Branch-mode lowering over a binding-free list preserves `ρ`: an `if`'s
arms preserve it (`arm_rho`) and the rest stays in the outer env, so with no
`varDecl`/`assign` (impossible for `ArmStmts`) nothing rebinds. The
loop-body worker cites this for an `ifStmtBreak` tail: after an arm `break`
the static exit env is exactly the `if`-point env, matching the HIR env the
`break` stopped in. -/
theorem lowerStmtsCFG_branchArm_rho (budget : Nat) :
    ∀ (bId : MIR.BlockId) (cont : Option MIR.BlockId) (ρ : List (HIR.Id × ValId))
      (supply nextB : Nat) (lastVal : ValId) (hasVal : Bool)
      (loop : Option LoopInfo)
      (ss : List HIR.Stmt) (L : Lowered),
      lowerStmtsCFG bId cont false ρ supply nextB lastVal hasVal loop ss = some L →
      ArmStmts budget ss →
      L.ρ = ρ := by
  intro bId cont ρ supply nextB lastVal hasVal loop ss L h hss
  induction hss generalizing bId cont ρ supply nextB lastVal hasVal loop L with
  | nil =>
      simp only [lowerStmtsCFG.eq_def] at h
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
          cases hr : lowerStmtsCFG bId cont false ρ s1 nextB v0 true loop rest with
          | none => rw [hr] at h; simp at h
          | some q =>
              rw [hr] at h
              obtain rfl := Option.some.inj h
              show q.ρ = ρ
              exact ih _ _ _ _ _ _ _ _ _ hr
  | nop rest hrs ih =>
      simp only [lowerStmtsCFG] at h
      cases hr : lowerStmtsCFG bId cont false ρ supply nextB lastVal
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
                      show lr.ρ = ρ
                      exact ihr _ _ _ _ _ _ _ _ _ hr
  | returnStmt e rest hstr _ =>
      simp only [lowerStmtsCFG] at h
      cases he : lowerExpr ρ supply e with
      | none => rw [he] at h; simp at h
      | some p =>
          obtain ⟨v, ie, s1⟩ := p
          rw [he] at h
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

/-- A block whose instructions are phi-free runs the same from any
predecessor edge: the program parameter is inert on non-phis
(`execInstrsFullFromIn_eq`) and the terminator dispatch never consults the
edge. The worker uses it to align the rest segment's entry (reached from
the arm's exit) with the induction hypothesis (stated from the rest's own
exit). -/
theorem execBlockFromIn_prev_irrelevant_of_noPhi (prog : Program) (F : Nat)
    (f : Func) (prev1 prev2 : Option MIR.BlockId) (b : Block)
    (fenv : FullEnv)
    (h : ∀ dst pred src, .phi dst pred src ∉ b.instrs) :
    execBlockFromIn prog F f prev1 b fenv =
      execBlockFromIn prog F f prev2 b fenv := by
  cases F with
  | zero => rfl
  | succ F' =>
      have h1 : ∀ (p : Option MIR.BlockId),
          execInstrsFullFromIn prog p fenv b.instrs =
            execInstrsFull fenv b.instrs :=
        fun p => execInstrsFullFromIn_of_noPhi prog p fenv b.instrs h
      simp only [execBlockFromIn, h1]

/-- The assembly's exit is the tail's exit: with `[J]` emitted before
`lr.blocks`, `getLast?` finds the tail's last block (or `J` itself when the
tail is block-free, whose id is the join). The worker rewrites its goal
with this to meet the rest segment's induction hypothesis. -/
theorem if_assembly_exit {lt le lr : List Block} {T E J : Block}
    {bId nextJoin : MIR.BlockId}
    (hJ : J.id = nextJoin) :
    (((lt ++ [T] ++ le ++ [E] ++ [J] ++ lr).getLast?.map
      (fun b => b.id)).getD bId) =
    ((lr.getLast?.map (fun b => b.id)).getD nextJoin) := by
  cases hlr : lr with
  | nil =>
      subst hlr
      have hX : (lt ++ [T] ++ le ++ [E] ++ [J]).getLast? = some J :=
        List.getLast?_concat
      rw [List.append_nil, hX]
      show J.id = nextJoin
      exact hJ
  | cons hd tl =>
      have hne : hd :: tl ≠ [] := by simp
      have hsome : (hd :: tl).getLast? = some ((hd :: tl).getLast hne) :=
        (List.getLast?_eq_some_getLast hne).symm
      have h1 : (lt ++ [T] ++ le ++ [E] ++ [J] ++ (hd :: tl)).getLast? =
          (hd :: tl).getLast? := by
        rw [List.getLast?_append, hsome]
        rfl
      rw [h1, hsome]
      simp

/-- `getLast?` only returns members: the worker needs it to place an arm's
exit block inside its id range. -/
theorem getLast?_mem {α : Type} :
    ∀ {l : List α} {a : α}, l.getLast? = some a → a ∈ l
  | [], _ => by
      intro h
      exact absurd h (by simp)
  | hd :: tl, _ => by
      intro h
      have hne : hd :: tl ≠ [] := by simp
      have hg := List.getLast?_eq_some_getLast hne
      rw [hg] at h
      have ha : _ = (hd :: tl).getLast hne := (Option.some.inj h).symm
      rw [ha]
      exact List.getLast_mem hne

/-- An arrival label from an arm entry or arm block can never equal the
rest exit: entries sit strictly below the join id, arm blocks sit below
the rest floor, and the rest exit is the join id or a rest block. Used
to discharge the FALL-gated `RelEnv` implication at arm-abort sites. -/
theorem arrNe_restExit {arr e armLo armHi restLo exitD : Nat}
    {arm lr : List Block} (harr : arr = e ∨ arr ∈ arm.map Block.id)
    (hrange_arm : ∀ b ∈ arm, armLo ≤ b.id ∧ b.id < armHi)
    (hrange_rest : ∀ b ∈ lr, restLo ≤ b.id)
    (hne_entry : e ≠ exitD) (hexit_lt : exitD < armLo)
    (he2 : e + 1 + 1 ≤ restLo) (hchain : armHi ≤ restLo) :
    arr ≠ ((lr.getLast?.map fun b => b.id)).getD exitD := by

  intro hEq
  cases harr with
  | inl heq =>
      subst heq
      cases hlast : lr.getLast? with
      | none =>
          rw [hlast] at hEq
          simp only [Option.map_none, Option.getD_none] at hEq
          exact absurd hEq hne_entry
      | some bb =>
          have hbr := hrange_rest bb (getLast?_mem hlast)
          rw [hlast] at hEq
          simp only [Option.map_some, Option.getD_some] at hEq
          omega
  | inr hmem =>
      obtain ⟨b, hb, hid⟩ := List.mem_map.mp hmem
      have hid' : b.id = arr := hid
      have hbnd := hrange_arm b hb
      cases hlast : lr.getLast? with
      | none =>
          rw [hlast] at hEq
          simp only [Option.map_none, Option.getD_none] at hEq
          omega
      | some bb =>
          have hbr := hrange_rest bb (getLast?_mem hlast)
          rw [hlast] at hEq
          simp only [Option.map_some, Option.getD_some] at hEq
          have hlt : b.id < bb.id :=
            Nat.lt_of_lt_of_le hbnd.2 (Nat.le_trans hchain hbr)
          rw [hid', hEq] at hlt
          exact Nat.lt_irrefl _ hlt


end Morph.HIRToMIRCorrect
