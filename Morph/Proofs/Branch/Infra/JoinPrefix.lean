/- Copyright 2024-2025 The Morph Project Authors
SPDX-License-Identifier: Apache-2.0
-/
import Morph.Proofs.Branch.Infra.InstrsPure

/-! ## JoinPrefix (split from `Infra`) -/

namespace Morph.HIRToMIRCorrect

open Morph.Core
open Morph.HIRToMIR
open Morph.MIR
open Morph.Frontend.HIREval
open Morph.Frontend.HIRInterp

/-- Merge-phi execution (C2c join core): running the merge phis from the
taken arm's exit block writes each merged id's fresh register with the
value that id holds in the arm-exit env, and leaves every other register
untouched. The caller supplies the arm-exit values (`hvals`: every merged
id's arm-exit register is bound in the arrival env) and arm-register
freshness (`hfreshT`: arm-exit registers sit strictly below the merge
window, so later pairs cannot clobber the sources earlier pairs read).
The taken arm is `predT` here; the symmetric `predE` case is the same
lemma with the arm sides swapped. The future top-level binding-arm join
feeds this `hvals` from the arm-exit `RelEnv` plus a binds-literals fact,
`hfreshT` from arm freshness, and assembles `RelEnv` over `ρm` from the
two conclusions plus `mkMergePhis_lookup_unmerged`/`_mem`. -/
theorem mkMergePhis_exec (prog : Program)
    {ρ ltρ leρ : List (HIR.Id × ValId)} {s : Nat}
    {predT predE : MIR.BlockId} {mids : List HIR.Id}
    {mphis : List Instr} {s2 : Nat} {ρm : List (HIR.Id × ValId)}
    (hmk : mkMergePhis ρ ltρ leρ s predT predE mids = some (mphis, s2, ρm))
    {fenv : FullEnv} {p : MIR.BlockId}
    (hT : predT = p) (hE : predE ≠ p)
    (hvals : ∀ id ∈ mids, ∀ srcT : ValId, rhoLookup ltρ id = some srcT →
      ∃ w, fenv.env srcT = some w)
    (hfreshT : ∀ id srcT, id ∈ mids → rhoLookup ltρ id = some srcT →
      srcT < s) :
    ∃ fenv', execInstrsFullFromIn prog (some p) fenv mphis = some fenv' ∧
      (∀ id r, id ∈ mids → rhoLookup ρm id = some r →
        ∀ srcT w, rhoLookup ltρ id = some srcT → fenv.env srcT = some w →
        fenv'.env r = some w) ∧
      (∀ r', r' < s ∨ s2 ≤ r' → fenv'.env r' = fenv.env r') := by
  revert hmk hvals hfreshT
  induction mids generalizing ρ s fenv mphis s2 ρm with
  | nil =>
      intro hmk _ _
      simp only [mkMergePhis] at hmk
      obtain ⟨rfl, rfl, rfl⟩ := Option.some.inj hmk
      refine ⟨fenv, by simp [execInstrsFullFromIn_eq], ?_, ?_⟩
      · intro id r hmem
        simp at hmem
      · intro r' _
        rfl
  | cons mid mids ih =>
      intro hmk hvals hfreshT
      simp only [mkMergePhis] at hmk
      cases hT0 : rhoLookup ltρ mid with
      | none => rw [hT0] at hmk; simp at hmk
      | some srcT =>
          rw [hT0] at hmk
          cases hE0 : rhoLookup leρ mid with
          | none => rw [hE0] at hmk; simp at hmk
          | some srcE =>
              rw [hE0] at hmk
              cases hrec : mkMergePhis ρ ltρ leρ (s + 1) predT predE mids with
              | none => rw [hrec] at hmk; simp at hmk
              | some q =>
                  obtain ⟨phis', s'', ρ''⟩ := q
                  rw [hrec] at hmk
                  obtain ⟨rfl, rfl, rfl⟩ := Option.some.inj hmk
                  obtain ⟨w, hw⟩ := hvals mid (List.mem_cons_self ..) srcT hT0
                  have hvals_tail : ∀ id ∈ mids, ∀ srcT' : ValId,
                      rhoLookup ltρ id = some srcT' →
                      ∃ w', (fenv.env.update s w) srcT' = some w' := by
                    intro id hmem srcT' hlook
                    obtain ⟨w', hw'⟩ := hvals id
                      (List.mem_cons_of_mem _ hmem) srcT' hlook
                    have hlt : srcT' < s := hfreshT id srcT'
                      (List.mem_cons_of_mem _ hmem) hlook
                    have hne : srcT' ≠ s := Nat.ne_of_lt hlt
                    exact ⟨w', by simp [Env.update, hne, hw']⟩
                  have hfreshT_tail : ∀ id srcT', id ∈ mids →
                      rhoLookup ltρ id = some srcT' → srcT' < s + 1 := by
                    intro id srcT' hmem hlook
                    have hlt : srcT' < s := hfreshT id srcT'
                      (List.mem_cons_of_mem _ hmem) hlook
                    exact Nat.lt_of_lt_of_le hlt (Nat.le_succ s)
                  obtain ⟨fenv', hexec_tail, hvals_tail, hframe_tail⟩ :=
                    ih (fenv := ⟨fenv.env.update s w, fenv.store⟩) hrec
                      hvals_tail hfreshT_tail
                  have hexec_head : execInstrsFullFromIn prog (some p) fenv
                      ([MIR.Instr.phi s predT srcT,
                        MIR.Instr.phi s predE srcE] ++ phis') =
                      execInstrsFullFromIn prog (some p)
                        ⟨fenv.env.update s w, fenv.store⟩ phis' :=
                    execInstrsFullFromIn_phis_hit prog p fenv s predT predE
                      srcT srcE phis' w hT hE hw
                  refine ⟨fenv', by rw [hexec_head]; exact hexec_tail, ?_, ?_⟩
                  · intro id r hmem hlook srcT' w' hlookT hw'
                    by_cases heq : id = mid
                    · subst heq
                      rw [rhoLookup_cons_head] at hlook
                      obtain rfl := Option.some.inj hlook
                      have hsrc : srcT' = srcT := Option.some.inj
                        (hlookT.symm.trans hT0)
                      rw [hsrc] at hw'
                      have hw'w : w = w' := Option.some.inj
                        (hw.symm.trans hw')
                      rw [← hw'w]
                      have hframe_s : fenv'.env s =
                          (fenv.env.update s w) s :=
                        hframe_tail s (Or.inl (Nat.lt_succ_self s))
                      rw [hframe_s]
                      simp [Env.update]
                    · have hmem_tail : id ∈ mids := by
                        rcases List.mem_cons.mp hmem with h | h
                        · exact absurd h heq
                        · exact h
                      rw [rhoLookup_cons_ne (Ne.symm heq)] at hlook
                      have hw1 : (fenv.env.update s w) srcT' = some w' := by
                        have hlt : srcT' < s := hfreshT id srcT'
                          (List.mem_cons_of_mem _ hmem_tail) hlookT
                        have hne : srcT' ≠ s := Nat.ne_of_lt hlt
                        simp [Env.update, hne, hw']
                      exact hvals_tail id r hmem_tail hlook srcT' w' hlookT hw1
                  · intro r' hr'
                    have h1 : fenv'.env r' = (fenv.env.update s w) r' := by
                      apply hframe_tail
                      rcases hr' with hlt | hge
                      · exact Or.inl (Nat.lt_of_lt_of_le hlt (Nat.le_succ s))
                      · exact Or.inr hge
                    rw [h1]
                    rcases hr' with hlt | hge
                    · have hne : r' ≠ s := Nat.ne_of_lt hlt
                      simp [Env.update, hne]
                    · have hlt2 : s < s2 := by
                        have hle := mkMergePhis_le hrec
                        omega
                      have hne : r' ≠ s := by omega
                      simp [Env.update, hne]

/-- Else-side merge-phis execution (C2c mirror): the same per-pair induction
as `mkMergePhis_exec`, but arriving from `predE` — the head pair misses
then hits (`phi_miss`/`phi_hit` instead of `phis_hit`), and values plus
freshness come from the else arm (`leρ`). The else-side join peel cites
this for the merge tail. -/
theorem mkMergePhis_execE (prog : Program)
    {ρ ltρ leρ : List (HIR.Id × ValId)} {s : Nat}
    {predT predE : MIR.BlockId} {mids : List HIR.Id}
    {mphis : List Instr} {s2 : Nat} {ρm : List (HIR.Id × ValId)}
    (hmk : mkMergePhis ρ ltρ leρ s predT predE mids = some (mphis, s2, ρm))
    {fenv : FullEnv} {p : MIR.BlockId}
    (hT : predT ≠ p) (hE : predE = p)
    (hvals : ∀ id ∈ mids, ∀ srcE : ValId, rhoLookup leρ id = some srcE →
      ∃ w, fenv.env srcE = some w)
    (hfreshE : ∀ id srcE, id ∈ mids → rhoLookup leρ id = some srcE →
      srcE < s) :
    ∃ fenv', execInstrsFullFromIn prog (some p) fenv mphis = some fenv' ∧
      (∀ id r, id ∈ mids → rhoLookup ρm id = some r →
        ∀ srcE w, rhoLookup leρ id = some srcE → fenv.env srcE = some w →
        fenv'.env r = some w) ∧
      (∀ r', r' < s ∨ s2 ≤ r' → fenv'.env r' = fenv.env r') := by
  revert hmk hvals hfreshE
  induction mids generalizing ρ s fenv mphis s2 ρm with
  | nil =>
      intro hmk _ _
      simp only [mkMergePhis] at hmk
      obtain ⟨rfl, rfl, rfl⟩ := Option.some.inj hmk
      refine ⟨fenv, by simp [execInstrsFullFromIn_eq], ?_, ?_⟩
      · intro id r hmem
        simp at hmem
      · intro r' _
        rfl
  | cons mid mids ih =>
      intro hmk hvals hfreshE
      simp only [mkMergePhis] at hmk
      cases hT0 : rhoLookup ltρ mid with
      | none => rw [hT0] at hmk; simp at hmk
      | some srcT =>
          rw [hT0] at hmk
          cases hE0 : rhoLookup leρ mid with
          | none => rw [hE0] at hmk; simp at hmk
          | some srcE =>
              rw [hE0] at hmk
              cases hrec : mkMergePhis ρ ltρ leρ (s + 1) predT predE mids with
              | none => rw [hrec] at hmk; simp at hmk
              | some q =>
                  obtain ⟨phis', s'', ρ''⟩ := q
                  rw [hrec] at hmk
                  obtain ⟨rfl, rfl, rfl⟩ := Option.some.inj hmk
                  obtain ⟨w, hw⟩ := hvals mid (List.mem_cons_self ..) srcE hE0
                  have hvals_tail : ∀ id ∈ mids, ∀ srcE' : ValId,
                      rhoLookup leρ id = some srcE' →
                      ∃ w', (fenv.env.update s w) srcE' = some w' := by
                    intro id hmem srcE' hlook
                    obtain ⟨w', hw'⟩ := hvals id
                      (List.mem_cons_of_mem _ hmem) srcE' hlook
                    have hlt : srcE' < s := hfreshE id srcE'
                      (List.mem_cons_of_mem _ hmem) hlook
                    have hne : srcE' ≠ s := Nat.ne_of_lt hlt
                    exact ⟨w', by simp [Env.update, hne, hw']⟩
                  have hfreshE_tail : ∀ id srcE', id ∈ mids →
                      rhoLookup leρ id = some srcE' → srcE' < s + 1 := by
                    intro id srcE' hmem hlook
                    have hlt : srcE' < s := hfreshE id srcE'
                      (List.mem_cons_of_mem _ hmem) hlook
                    exact Nat.lt_of_lt_of_le hlt (Nat.le_succ s)
                  obtain ⟨fenv', hexec_tail, hvals_tail, hframe_tail⟩ :=
                    ih (fenv := ⟨fenv.env.update s w, fenv.store⟩) hrec
                      hvals_tail hfreshE_tail
                  have hexec_head : execInstrsFullFromIn prog (some p) fenv
                      ([MIR.Instr.phi s predT srcT,
                        MIR.Instr.phi s predE srcE] ++ phis') =
                      execInstrsFullFromIn prog (some p)
                        ⟨fenv.env.update s w, fenv.store⟩ phis' := by
                    simp only [List.cons_append, List.nil_append]
                    rw [execInstrsFullFromIn_eq, execInstrsFullFromIn_eq,
                      execInstrsFullFrom_phi_miss _ _ _ _ _ _ hT,
                      execInstrsFullFrom_phi_hit _ _ _ _ _ _ hE, hw]
                  refine ⟨fenv', by rw [hexec_head]; exact hexec_tail, ?_, ?_⟩
                  · intro id r hmem hlook srcE' w' hlookE hw'
                    by_cases heq : id = mid
                    · subst heq
                      rw [rhoLookup_cons_head] at hlook
                      obtain rfl := Option.some.inj hlook
                      have hsrc : srcE' = srcE := Option.some.inj
                        (hlookE.symm.trans hE0)
                      rw [hsrc] at hw'
                      have hw'w : w = w' := Option.some.inj
                        (hw.symm.trans hw')
                      rw [← hw'w]
                      have hframe_s : fenv'.env s =
                          (fenv.env.update s w) s :=
                        hframe_tail s (Or.inl (Nat.lt_succ_self s))
                      rw [hframe_s]
                      simp [Env.update]
                    · have hmem_tail : id ∈ mids := by
                        rcases List.mem_cons.mp hmem with h | h
                        · exact absurd h heq
                        · exact h
                      rw [rhoLookup_cons_ne (Ne.symm heq)] at hlook
                      have hw1 : (fenv.env.update s w) srcE' = some w' := by
                        have hlt : srcE' < s := hfreshE id srcE'
                          (List.mem_cons_of_mem _ hmem_tail) hlookE
                        have hne : srcE' ≠ s := Nat.ne_of_lt hlt
                        simp [Env.update, hne, hw']
                      exact hvals_tail id r hmem_tail hlook srcE' w' hlookE hw1
                  · intro r' hr'
                    have h1 : fenv'.env r' = (fenv.env.update s w) r' := by
                      apply hframe_tail
                      rcases hr' with hlt | hge
                      · exact Or.inl (Nat.lt_of_lt_of_le hlt (Nat.le_succ s))
                      · exact Or.inr hge
                    rw [h1]
                    rcases hr' with hlt | hge
                    · have hne : r' ≠ s := Nat.ne_of_lt hlt
                      simp [Env.update, hne]
                    · have hlt2 : s < s2 := by
                        have hle := mkMergePhis_le hrec
                        omega
                      have hne : r' ≠ s := by omega
                      simp [Env.update, hne]

/-- The full join prefix (value-phi pair then merge phis) executes with
per-merged values plus the value register: the value write lands below the
merge window (`hvm`), so it never clobbers an arm register (`hne`), and the
merge-phi frame composes with the value write for every register but `vm`.
The future top-level binding-arm `RelEnv` assembly cites this for the MIR
side; it supplies `hvals` from the arm-exit relation and `hfreshT`/`hne`/
`hvm` from arm freshness plus supply monotonicity. -/
theorem joinPrefix_exec (prog : Program)
    {ρ ltρ leρ : List (HIR.Id × ValId)} {s : Nat}
    {predT predE : MIR.BlockId} {p : MIR.BlockId}
    {vm vT vE : ValId} {wv : Value}
    {mphis : List Instr} {s2 : Nat} {ρm : List (HIR.Id × ValId)}
    (hmk : mkMergePhis ρ ltρ leρ s predT predE (mergeIds ρ ltρ leρ) =
      some (mphis, s2, ρm))
    {fenvT : FullEnv}
    (hT : predT = p) (hE : predE ≠ p)
    (hvalT : fenvT.env vT = some wv)
    (hvals : ∀ id ∈ mergeIds ρ ltρ leρ, ∀ srcT : ValId,
      rhoLookup ltρ id = some srcT → ∃ w, fenvT.env srcT = some w)
    (hfreshT : ∀ id srcT, id ∈ mergeIds ρ ltρ leρ →
      rhoLookup ltρ id = some srcT → srcT < s)
    (hne : ∀ id srcT, id ∈ mergeIds ρ ltρ leρ →
      rhoLookup ltρ id = some srcT → srcT ≠ vm)
    (hvm : vm < s) :
    ∃ fenv' : FullEnv,
      execInstrsFullFromIn prog (some p) fenvT
        ([MIR.Instr.phi vm predT vT, MIR.Instr.phi vm predE vE] ++ mphis) =
        some fenv' ∧
      fenv'.env vm = some wv ∧
      (∀ id r, id ∈ mergeIds ρ ltρ leρ → rhoLookup ρm id = some r →
        ∀ srcT w, rhoLookup ltρ id = some srcT → fenvT.env srcT = some w →
        fenv'.env r = some w) ∧
      (∀ r', (r' < s ∨ s2 ≤ r') → r' ≠ vm →
        fenv'.env r' = fenvT.env r') := by
  have hexec_head : execInstrsFullFromIn prog (some p) fenvT
      ([MIR.Instr.phi vm predT vT, MIR.Instr.phi vm predE vE] ++ mphis) =
      execInstrsFullFromIn prog (some p)
        ⟨fenvT.env.update vm wv, fenvT.store⟩ mphis :=
    execInstrsFullFromIn_phis_hit prog p fenvT vm predT predE
      vT vE mphis wv hT hE hvalT
  have hvals1 : ∀ id ∈ mergeIds ρ ltρ leρ, ∀ srcT : ValId,
      rhoLookup ltρ id = some srcT →
      ∃ w, (fenvT.env.update vm wv) srcT = some w := by
    intro id hmem srcT hlook
    obtain ⟨w, hw⟩ := hvals id hmem srcT hlook
    have hne' : srcT ≠ vm := hne id srcT hmem hlook
    exact ⟨w, by simp [Env.update, hne', hw]⟩
  obtain ⟨fenv', hexec_tail, hvals_tail, hframe_tail⟩ :=
    mkMergePhis_exec prog (fenv := ⟨fenvT.env.update vm wv, fenvT.store⟩)
      hmk (p := p) hT hE hvals1 hfreshT
  refine ⟨fenv', by rw [hexec_head]; exact hexec_tail, ?_, ?_, ?_⟩
  · have h1 : fenv'.env vm = (fenvT.env.update vm wv) vm :=
      hframe_tail vm (Or.inl hvm)
    simpa [Env.update] using h1
  · intro id r hmem hlook srcT w hlookT hwT
    have hne' : srcT ≠ vm := hne id srcT hmem hlookT
    have hw1 : (fenvT.env.update vm wv) srcT = some w := by
      simp [Env.update, hne', hwT]
    exact hvals_tail id r hmem hlook srcT w hlookT hw1
  · intro r' hr hne'
    have h1 : fenv'.env r' = (fenvT.env.update vm wv) r' :=
      hframe_tail r' hr
    rw [h1]
    simp [Env.update, hne']


end Morph.HIRToMIRCorrect
