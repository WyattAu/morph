/- Copyright 2024-2025 The Morph Project Authors
SPDX-License-Identifier: Apache-2.0
-/
import Morph.Proofs.Branch.Oracle.WhileCorrect

/-! ## Membership (split from `Oracle`) -/

namespace Morph.HIRToMIRCorrect

open Morph.Core
open Morph.HIRToMIR
open Morph.MIR
open Morph.Frontend.HIREval
open Morph.Frontend.HIRInterp

/-- `dedupIds` keeps every member (first occurrence survives the fold). -/
theorem dedupIds_mem {ids : List HIR.Id} {id : HIR.Id}
    (hmem : id ∈ ids) : id ∈ dedupIds ids := by
  have aux : ∀ (l acc : List HIR.Id) (x : HIR.Id),
      x ∈ acc ∨ x ∈ l →
        x ∈ l.foldl (fun acc j => if acc.contains j then acc else acc ++ [j]) acc := by
    intro l acc x hx
    induction l generalizing acc with
    | nil =>
        simp only [List.foldl_nil]
        rcases hx with hx | hx
        · exact hx
        · simp at hx
    | cons hd tl ih =>
        simp only [List.foldl_cons]
        by_cases hc : (acc.contains hd) = true
        · have hstep : x ∈ acc ∨ x ∈ tl := by
            rcases hx with hx | hx
            · exact Or.inl hx
            · simp only [List.mem_cons] at hx
              rcases hx with rfl | hx
              · exact Or.inl (List.contains_iff_mem.mp hc)
              · exact Or.inr hx
          rw [if_pos hc]
          exact ih _ hstep
        · have hstep : x ∈ (acc ++ [hd]) ∨ x ∈ tl := by
            rcases hx with hx | hx
            · exact Or.inl (List.mem_append_left _ hx)
            · simp only [List.mem_cons] at hx
              rcases hx with rfl | hx
              · exact Or.inl (List.mem_append_right _ (List.mem_cons_self ..))
              · exact Or.inr hx
          rw [if_neg hc]
          rcases hstep with hstep | hstep
          · exact ih _ (Or.inl hstep)
          · exact ih _ (Or.inr hstep)
  exact aux ids [] id (Or.inr hmem)

/-- Unmerged ids look up identically on both sides: if `id` occurs in the
pre-branch env but the merge set skips it, neither arm exit rebinds it.
The fold adds exactly the differing ids it reaches with a clean
accumulator (`List.contains` reflects membership via the `LawfulBEq`
instance above); contraposing gives agreement. The future merge-join
`RelEnv` assembly cites this for the unmerged part of `ρm` transport. -/
theorem mergeIds_agree {ρ ltρ leρ : List (HIR.Id × ValId)} {id : HIR.Id}
    (hmem : id ∈ ρ.map Prod.fst) (hnin : id ∉ mergeIds ρ ltρ leρ) :
    rhoLookup ltρ id = rhoLookup ρ id ∧ rhoLookup leρ id = rhoLookup ρ id := by
  have hmono : ∀ (l acc : List HIR.Id) (x : HIR.Id), x ∈ acc →
      x ∈ l.foldl (fun acc j =>
        if acc.contains j then acc
        else if rhoLookup ltρ j != rhoLookup ρ j ||
                rhoLookup leρ j != rhoLookup ρ j then acc ++ [j]
        else acc) acc := by
    intro l acc x hx
    induction l generalizing acc with
    | nil => simpa [List.foldl_nil]
    | cons hd tl ih =>
        simp only [List.foldl_cons]
        by_cases hc : acc.contains hd = true
        · rw [if_pos hc]
          exact ih acc hx
        · rw [if_neg hc]
          by_cases hd2 : (rhoLookup ltρ hd != rhoLookup ρ hd ||
              rhoLookup leρ hd != rhoLookup ρ hd) = true
          · rw [if_pos hd2]
            exact ih _ (List.mem_append_left _ hx)
          · rw [if_neg hd2]
            exact ih acc hx
  have aux : ∀ (l acc : List HIR.Id),
      (∀ x ∈ acc, rhoLookup ltρ x ≠ rhoLookup ρ x ∨
        rhoLookup leρ x ≠ rhoLookup ρ x) →
      (∀ x ∈ acc, x ≠ id) →
      (rhoLookup ltρ id ≠ rhoLookup ρ id ∨
        rhoLookup leρ id ≠ rhoLookup ρ id) →
      id ∈ l →
      id ∈ l.foldl (fun acc j =>
        if acc.contains j then acc
        else if rhoLookup ltρ j != rhoLookup ρ j ||
                rhoLookup leρ j != rhoLookup ρ j then acc ++ [j]
        else acc) acc := by
    intro l acc hdiff hne hD hmeml
    induction l generalizing acc with
    | nil => simp at hmeml
    | cons hd tl ih =>
        simp only [List.foldl_cons]
        by_cases hc : acc.contains hd = true
        · rw [if_pos hc]
          have hstep : id ∈ tl := by
            rcases List.mem_cons.mp hmeml with h | h
            · subst h
              exact absurd rfl (hne id (List.contains_iff_mem.mp hc))
            · exact h
          exact ih acc hdiff hne hstep
        · rw [if_neg hc]
          by_cases hd2 : (rhoLookup ltρ hd != rhoLookup ρ hd ||
              rhoLookup leρ hd != rhoLookup ρ hd) = true
          · rw [if_pos hd2]
            have hDhd : rhoLookup ltρ hd ≠ rhoLookup ρ hd ∨
                rhoLookup leρ hd ≠ rhoLookup ρ hd := by
              simpa using hd2
            by_cases heq : hd = id
            · have hid : id ∈ acc ++ [hd] := by
                rw [heq]
                exact List.mem_append_right _ (List.mem_cons_self ..)
              exact hmono tl (acc ++ [hd]) id hid
            · have hdiff' : ∀ x ∈ acc ++ [hd],
                  rhoLookup ltρ x ≠ rhoLookup ρ x ∨
                    rhoLookup leρ x ≠ rhoLookup ρ x := by
                intro x hx
                rcases List.mem_append.mp hx with hx | hx
                · exact hdiff x hx
                · rw [List.mem_singleton.mp hx]
                  exact hDhd
              have hne' : ∀ x ∈ acc ++ [hd], x ≠ id := by
                intro x hx
                rcases List.mem_append.mp hx with hx | hx
                · exact hne x hx
                · rw [List.mem_singleton.mp hx]
                  exact heq
              have hmemt : id ∈ tl := by
                rcases List.mem_cons.mp hmeml with h | h
                · exact absurd h.symm heq
                · exact h
              exact ih (acc ++ [hd]) hdiff' hne' hmemt
          · rw [if_neg hd2]
            have hstep : id ∈ tl := by
              rcases List.mem_cons.mp hmeml with h | h
              · subst h
                have hcon : ¬ (rhoLookup ltρ id ≠ rhoLookup ρ id ∨
                    rhoLookup leρ id ≠ rhoLookup ρ id) := by
                  simpa using hd2
                exact absurd hD hcon
              · exact h
            exact ih acc hdiff hne hstep
  have hDIFF : ¬ (rhoLookup ltρ id ≠ rhoLookup ρ id ∨
      rhoLookup leρ id ≠ rhoLookup ρ id) := by
    intro hD
    have hfin := aux (ρ.map Prod.fst) [] (by simp) (by simp) hD hmem
    exact hnin hfin
  rw [not_or] at hDIFF
  obtain ⟨h1, h2⟩ := hDIFF
  exact ⟨by simpa using h1, by simpa using h2⟩

/-- Updates for other ids preserve lookups through `mkCarried`. -/
theorem mkCarried_lookup_ne {ρ : List (HIR.Id × ValId)} {s : Nat}
    {ids : List HIR.Id} {cs : List (HIR.Id × ValId)} {s' : Nat}
    {ρ' : List (HIR.Id × ValId)} {id : HIR.Id}
    (hne : id ∉ ids)
    (h : mkCarried ρ s ids = some (cs, s', ρ')) :
    rhoLookup ρ' id = rhoLookup ρ id := by
  induction ids generalizing ρ s cs s' ρ' with
  | nil =>
      simp only [mkCarried] at h
      obtain ⟨rfl, rfl, rfl⟩ := h
      rfl
  | cons hd tl ih =>
      simp only [mkCarried] at h
      cases hρ : rhoLookup ρ hd with
      | none => rw [hρ] at h; simp at h
      | some _ =>
          rw [hρ] at h
          cases hrec : mkCarried (updAssoc ρ hd s) (s + 1) tl with
          | none => rw [hrec] at h; simp at h
          | some q =>
              obtain ⟨cs', s'', ρ''⟩ := q
              rw [hrec] at h
              obtain ⟨rfl, rfl, rfl⟩ := h
              have hne_hd : ¬ hd = id :=
                fun heq => hne (heq ▸ List.mem_cons_self ..)
              have hne_tl : id ∉ tl := fun hm => hne (List.mem_cons_of_mem _ hm)
              have hstep : rhoLookup (updAssoc ρ hd s) id = rhoLookup ρ id :=
                rhoLookup_updAssoc_ne hne_hd ρ
              exact (ih hne_tl hrec).trans hstep

/-- Every id fed to `mkCarried` resolves through its carried pair: the
allocation for its (last) update is the final lookup, and the pair is in
the carried list. No deduplication hypothesis is needed — later updates
simply shadow earlier ones and the induction follows the last one. -/
theorem mkCarried_mem_lookup {ρ : List (HIR.Id × ValId)} {s : Nat}
    {ids : List HIR.Id} {cs : List (HIR.Id × ValId)} {s' : Nat}
    {ρ' : List (HIR.Id × ValId)} {id : HIR.Id}
    (hmem : id ∈ ids)
    (h : mkCarried ρ s ids = some (cs, s', ρ')) :
    ∃ r, rhoLookup ρ' id = some r ∧ (id, r) ∈ cs := by
  induction ids generalizing ρ s cs s' ρ' with
  | nil => simp at hmem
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
              have eL : ((hd, s) :: cs', s'', ρ'') = (cs, s', ρ') :=
                Option.some.inj h
              have e1 : (hd, s) :: cs' = cs := congrArg Prod.fst eL
              have e3 : ρ'' = ρ' := congrArg (Prod.snd ∘ Prod.snd) eL
              simp only [List.mem_cons] at hmem
              rcases hmem with rfl | hmem
              · by_cases htl : id ∈ tl
                · obtain ⟨r, hrlook, hrmem⟩ := ih htl hrec
                  have h2 := List.mem_cons_of_mem (id, s) hrmem
                  rw [e1] at h2
                  rw [e3] at hrlook
                  exact ⟨r, hrlook, h2⟩
                · refine ⟨s, ?_, ?_⟩
                  · rw [← e3]
                    have hpres : rhoLookup ρ'' id =
                        rhoLookup (updAssoc ρ id s) id :=
                      mkCarried_lookup_ne htl hrec
                    simp only [hpres, rhoLookup_updAssoc_id, hρ, Option.map_some]
                  · rw [← e1]
                    exact List.mem_cons_self ..
              · obtain ⟨r, hrlook, hrmem⟩ := ih hmem hrec
                have h2 := List.mem_cons_of_mem (hd, s) hrmem
                rw [e1] at h2
                rw [e3] at hrlook
                exact ⟨r, hrlook, h2⟩


end Morph.HIRToMIRCorrect
