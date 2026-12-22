/- Copyright 2024-2025 The Morph Project Authors
SPDX-License-Identifier: Apache-2.0 -/

import Morph.Proofs.TypeSoundness.StoreTyping.Progress

/-! ## Corollaries, frozen locations, end-to-end soundness, store bridge -/

namespace Morph.Specs.TypeSystem

open Morph.Core
open Morph.Syntax
open Morph.Semantics

/-! ## Memory-Safety Corollaries

These are the point of the development: heap operations on well-typed,
store-typed programs are never stuck, and a freed location is unreachable. -/

/-- A well-typed load never gets stuck. -/
theorem safety_load_not_stuck {σ : Store} {Δ : StoreTyp} {l : Loc} {τ : Typ}
    (hInv : StoreInv σ Δ) (hT : HasTypeS Δ [] [] (.refLoad (.lit (.loc l))) τ) :
    ∃ σ' e', Step σ (.refLoad (.lit (.loc l))) σ' e' := by
  rcases progressS hInv hT with hv | ⟨σ', e', hs⟩
  · exact absurd hv (not_isValue_refLoad _)
  · exact ⟨σ', e', hs⟩

/-- A well-typed store never gets stuck. -/
theorem safety_store_not_stuck {σ : Store} {Δ : StoreTyp} {l : Loc} {v : Value}
    {τ : Typ} (hInv : StoreInv σ Δ)
    (hT : HasTypeS Δ [] [] (.refStore (.lit (.loc l)) (.lit v) τ) .unitType) :
    ∃ σ' e', Step σ (.refStore (.lit (.loc l)) (.lit v) τ) σ' e' := by
  rcases progressS hInv hT with hv | ⟨σ', e', hs⟩
  · exact absurd hv (not_isValue_refStore _ _ _)
  · exact ⟨σ', e', hs⟩

/-- A well-typed free never gets stuck. -/
theorem safety_free_not_stuck {σ : Store} {Δ : StoreTyp} {l : Loc}
    (hInv : StoreInv σ Δ) (hT : HasTypeS Δ [] [] (.refFree (.lit (.loc l))) .unitType) :
    ∃ σ' e', Step σ (.refFree (.lit (.loc l))) σ' e' := by
  rcases progressS hInv hT with hv | ⟨σ', e', hs⟩
  · exact absurd hv (not_isValue_refFree _)
  · exact ⟨σ', e', hs⟩

/-- No use after free: after a well-typed free, the freed location is no longer
    declared by the resulting store typing, and it is recorded as freed. -/
theorem safety_no_use_after_free {σ σ' : Store} {l : Loc} {Δ : StoreTyp} {e' : Expr}
    (hInv : StoreInv σ Δ) (hT : HasTypeS Δ [] [] (.refFree (.lit (.loc l))) .unitType)
    (hStep : Step σ (.refFree (.lit (.loc l))) σ' e') :
    ∃ Δ', StoreInv σ' Δ' ∧ Δ' l = none ∧ l ∈ σ'.freed := by
  obtain ⟨τ, hΔ⟩ := hasTypeS_refFree_iso hT
  have hfreeStep : Store.free σ l = some σ' := by
    cases hStep with
    | ref_free_done _ _ _ => assumption
    | ref_free_step _ _ _ => exact False.elim (not_step_lit _ _ _ _ (by assumption))
  obtain ⟨htyped, hmem, _⟩ := free_invalidates_typed hInv.1 hΔ hfreeStep
  exact ⟨StoreTyp.erase Δ l, ⟨htyped, (free_invalidates_inv hInv hΔ hfreeStep).2⟩,
    StoreTyp.erase_eq _ _, by simpa using hmem⟩

/-- If a location is not declared in the store typing, no well-typed expression
    can dereference it: no use after free. -/
theorem safety_freed_not_dereferenceable {Δ : StoreTyp} {l : Loc} {t : Typ}
    (hl : Δ l = none) (h : HasTypeS Δ [] [] (.refLoad (.lit (.loc l))) t) : False := by
  obtain ⟨cap', hΔ⟩ := hasTypeS_refLoad_loc h
  rw [hl] at hΔ
  simp at hΔ

/-! ## Frozen Locations Are Not Writable (ADR-010 amendment) -/

/-- Inversion: a capability cast to `val` of a literal location is typable only
    if the location is declared at some source capability with `SafeCast` to
    `val` (i.e. the source is `iso` or `val` itself). -/
theorem hasTypeS_refCastVal_inv {Δ : StoreTyp} {ctx : List Typ} {Γ : TypEnv} {l : Loc}
    {τ : Typ} (h : HasTypeS Δ ctx Γ (.refCast (.lit (.loc l)) .val) (.refType .val τ)) :
    ∃ cap, Δ l = some (.refType cap τ) ∧ SafeCast cap .val := by
  cases h with
  | lift _ _ hT => exact False.elim (not_hasType_refCast hT)
  | refCast _ _ _ _ hΔ hsc _ => exact ⟨_, hΔ, hsc⟩
  | refCast_cong _ _ _ _ hE hsc _ => exact ⟨_, hasTypeS_lit_loc_ref' hE, hsc⟩

/-- Inversion: a store through a literal location is typable only if the
    location is declared with a *non-`val`* capability. This is the typed
    counterpart of the deny matrix: an immutable (`val`) reference cannot be
    mutated through. -/
theorem hasTypeS_refStore_cap_ne_val {Δ : StoreTyp} {ctx : List Typ} {Γ : TypEnv} {l : Loc}
    {v : Value} {τ : Typ} (h : HasTypeS Δ ctx Γ (.refStore (.lit (.loc l)) (.lit v) τ) .unitType) :
    ∃ cap, Δ l = some (.refType cap τ) ∧ cap ≠ .val := by
  cases h with
  | lift _ _ hT => exact False.elim (not_hasType_refStoreLit hT)
  | refStore _ _ _ _ hΔ _ hcap => exact ⟨_, hΔ, hcap⟩
  | refStore_cong _ _ _ _ hE _ hcap => exact ⟨_, hasTypeS_lit_loc_ref' hE, hcap⟩

/-- **Frozen locations are not writable** (ADR-010 amendment): after a
    well-typed cast of a location to `val`, the store typing declares it with
    the `val` capability, and no well-typed expression can store through it —
    both `refStore` rules demand `cap ≠ .val`. Freezing is sound precisely
    because `SafeCast` only reaches `val` from `iso`, whose uniqueness means
    no other alias could write anyway. -/
theorem safety_frozen_not_writable {σ σ' : Store} {Δ : StoreTyp} {e' : Expr} {loc : Loc}
    {τ : Typ}
    (hInv : StoreInv σ Δ)
    (hT : HasTypeS Δ [] [] (.refCast (.lit (.loc loc)) .val) (.refType .val τ))
    (hStep : Step σ (.refCast (.lit (.loc loc)) .val) σ' e') :
    ∃ Δ', StoreInv σ' Δ' ∧ Δ' loc = some (.refType .val τ) ∧
      ∀ {v : Value}, ValueType Δ' v τ →
        ¬ HasTypeS Δ' [] [] (.refStore (.lit (.loc loc)) (.lit v) τ) .unitType := by
  obtain ⟨cap₀, hΔ, hsc⟩ := hasTypeS_refCastVal_inv hT
  cases hStep with
  | ref_cast_step _ _ _ _ =>
      exact False.elim (not_step_lit _ _ _ _ (by assumption))
  | ref_cast_done _ _ _ _ _ =>
      refine ⟨StoreTyp.cast Δ loc .val τ, cast_preserves_inv hInv hΔ hsc,
        StoreTyp.cast_eq Δ loc .val τ, ?_⟩
      intro v _hv h
      obtain ⟨cap', hΔ', hc⟩ := hasTypeS_refStore_cap_ne_val h
      rw [StoreTyp.cast_eq Δ loc .val τ] at hΔ'
      injection hΔ' with h1
      injection h1 with h2 _
      exact hc h2.symm

/-! ## End-to-end soundness (loop 69)

The checker is sound (`checkType_sound_true`, proved in `InferenceSound.lean`)
and well-typed programs enjoy progress and preservation (proved in
`Morph.Proofs.TypeSoundness`). Composing them gives the end-to-end guarantee
for the store-free fragment: **a program the shipped checker accepts never
gets stuck, and every state it steps to is still well-typed.** The store-aware
counterparts are `progressS` / `preservationS` above; bridging `HasType` to
`HasTypeS` needs a store typing for the locations the program mentions and is
left to the safety corollaries' hypotheses. -/

/-- A checked program is a value or it steps. -/
theorem checked_progress {σ : Store} {e : Expr} {τ : Typ}
    (h : Morph.TypeChecker.checkType [] [] e τ = true) :
    IsValue e ∨ ∃ e', Step σ e σ e' :=
  Morph.Proofs.TypeSoundness.progress (checkType_sound_true [] [] e τ h)

/-- A checked program's step result is still well-typed. -/
theorem checked_preservation {σ σ' : Store} {e e' : Expr} {τ : Typ}
    (h : Morph.TypeChecker.checkType [] [] e τ = true)
    (hs : Step σ e σ' e') :
    HasType [] [] e' τ :=
  Morph.Proofs.TypeSoundness.preservation (checkType_sound_true [] [] e τ h) hs

/-- A run: the reflexive-transitive closure of `Step`, stated directly so the
end-to-end theorem needs no extra imports. -/
inductive Run : Store → Expr → Store → Expr → Prop where
  | refl : Run σ e σ e
  | tail : Run σ e σ₁ e₁ → Step σ₁ e₁ σ₂ e₂ → Run σ e σ₂ e₂

/-- A checked program stays well-typed along any run: induction on `Run`,
stepping through `preservation` at each step. -/
theorem checked_multistep_sound {σ σ' : Store} {e e' : Expr} {τ : Typ}
    (h : Morph.TypeChecker.checkType [] [] e τ = true)
    (hr : Run σ e σ' e') :
    HasType [] [] e' τ := by
  induction hr with
  | refl => exact checkType_sound_true [] [] e τ h
  | tail _ hstep ih =>
      exact Morph.Proofs.TypeSoundness.preservation ih hstep

/-! ## Store bridge (loop 70)

`HasTypeS.lift` embeds ordinary typing into store-aware typing at *any* store
typing; instantiating it at the empty store typing and pairing it with
`Morph.storeInv_empty` routes every checker-accepted closed program through
the store-aware `progressS` / `preservationS`. -/

/-- Ordinary typing embeds into store-aware typing at the empty store typing. -/
theorem hasType_to_hasTypeS_empty {e : Expr} {τ : Typ}
    (h : HasType [] [] e τ) : HasTypeS (fun _ => none) [] [] e τ :=
  HasTypeS.lift _ [] [] e τ h

/-- A checked program never gets stuck starting from the empty store. -/
theorem checked_progressS {e : Expr} {τ : Typ}
    (h : Morph.TypeChecker.checkType [] [] e τ = true) :
    IsValue e ∨ ∃ σ' e', Step Morph.Store.empty e σ' e' :=
  progressS Morph.storeInv_empty
    (hasType_to_hasTypeS_empty (checkType_sound_true [] [] e τ h))

/-- A checked program's step from the empty store lands in a well-typed state. -/
theorem checked_preservationS {σ' : Store} {e e' : Expr} {τ : Typ}
    (h : Morph.TypeChecker.checkType [] [] e τ = true)
    (hs : Step Morph.Store.empty e σ' e') :
    ∃ Δ', StoreInv σ' Δ' ∧ HasTypeS Δ' [] [] e' τ :=
  preservationS Morph.storeInv_empty
    (hasType_to_hasTypeS_empty (checkType_sound_true [] [] e τ h)) hs


end Morph.Specs.TypeSystem
