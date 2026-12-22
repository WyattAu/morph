/- Copyright 2024-2025 The Morph Project Authors
SPDX-License-Identifier: Apache-2.0 -/

import Morph.Proofs.TypeSoundness.StoreTyping.Basics

/-! ## Store-typed programs, progress, preservation (split from StoreTyping) -/

namespace Morph.Specs.TypeSystem

open Morph.Core
open Morph.Syntax
open Morph.Semantics

/-! ## Store-Typed Programs Never Change the Store

An expression typable without the store can never be a store operation that
*changes* the store: the three store-changing rules all mention a location
value, and `HasType` cannot type one. This is what lets `HasTypeS.lift` reuse the
store-free `preservation`. -/
theorem lift_step {σ σ' : Store} {bvs : List Typ} {Γ : TypEnv} {e e' : Expr} {τ : Typ}
    (hT : HasType bvs Γ e τ) (hStep : Step σ e σ' e') :
    σ' = σ ∧ HasType bvs Γ e' τ := by
  have hT' := Morph.Proofs.TypeSoundness.preservation hT hStep
  refine ⟨?_, hT'⟩
  cases hStep with
  | ref_load_done _ _ _ _ => exact False.elim (not_hasType_refLoadLit hT)
  | ref_store_done _ _ _ _ _ => exact False.elim (not_hasType_refStoreLit hT)
  | ref_free_done _ _ _ => exact False.elim (not_hasType_refFreeLit hT)
  | _ => rfl

/-- A step out of an expression typed at a *reference* type never changes the
    store: such an expression is a location value or a `refCreate`, and neither
    can be the source of a store rule. This is what makes the `_cong` typing
    rules composable with `progressS`. -/
theorem ref_typed_step_preserves {Δ : StoreTyp} :
    ∀ {e : Expr} {t : Typ} {cap : Capability} {τ : Typ},
      HasTypeS Δ [] [] e t → t = .refType cap τ →
        ∀ {σ σ' : Store} {e' : Expr}, Step σ e σ' e' → σ' = σ := by
  intro e t cap τ hE
  revert cap τ
  induction hE with
  | lift _ _ hT =>
      intro cap τ ht σ σ' e' hStep
      cases hStep with
      | ref_load_done _ _ _ _ => exact False.elim (not_hasType_refLoadLit hT)
      | ref_store_done _ _ _ _ _ => exact False.elim (not_hasType_refStoreLit hT)
      | ref_free_done _ _ _ => exact False.elim (not_hasType_refFreeLit hT)
      | _ => rfl
  | lit_val _ _ _ =>
      intro cap τ ht σ σ' e' hStep
      exact absurd hStep (not_step_lit _ _ _ _)
  | refLoad _ _ _ _ =>
      intro cap τ ht σ σ' e' hStep
      cases hStep with
      | ref_load_done _ _ _ _ => rfl
      | ref_load_step _ _ _ => exact absurd (by assumption) (not_step_lit _ _ _ _)
  | refLoad_cong _ _ _ _ ih =>
      intro cap τ ht σ σ' e' hStep
      cases hStep with
      | ref_load_step _ _ _ =>
          obtain ⟨rfl⟩ := ih rfl (by assumption : Step _ _ _ _)
          rfl
      | ref_load_done _ _ _ _ => rfl
      | ref_load_eval _ _ _ _ => rfl
  | refStore _ _ _ _ _ _ _ => intro cap τ ht; cases ht
  | refStore_cong _ _ _ _ _ _ _ => intro cap τ ht; cases ht
  | refFree _ _ _ => intro cap τ ht; cases ht
  | refFree_cong _ _ _ _ => intro cap τ ht; cases ht
  | refCreate _ _ _ _ _ =>
      intro cap τ ht σ σ' e' hStep
      cases hStep with
      | ref_create_step _ _ _ _ _ => exact absurd (by assumption) (not_step_lit _ _ _ _)
  | refCast _ _ _ _ _ _ _ =>
      intro cap τ ht σ σ' e' hStep
      cases hStep with
      | ref_cast_done _ _ _ _ _ => rfl
      | ref_cast_step _ _ _ _ =>
          exact absurd (by assumption) (not_step_lit _ _ _ _)
  | refCast_cong _ _ _ _ _ _ _ _ =>
      intro cap τ ht σ σ' e' hStep
      cases hStep with
      | ref_cast_step _ _ _ _ => rfl
      | ref_cast_done _ _ _ _ _ => rfl
      | ref_cast_eval _ _ _ _ _ => rfl
/-! ## Progress -/

set_option maxHeartbeats 1000000 in
/-- A well-typed program is a value or it steps. A step out of a store-aware
    typing derivation either keeps the store (non-store rules) or is one of the
    three store rules, which succeed because the invariant says the declared
    location is live and allocated (`load_ok`, `store_ok`, `free_ok`). -/
theorem progressS_gen : ∀ {σ : Store} {Δ : StoreTyp} {ctx : List Typ} {Γ : TypEnv}
    {e : Expr} {τ : Typ},
    ctx = [] → Γ = [] → StoreInv σ Δ → HasTypeS Δ ctx Γ e τ →
      IsValue e ∨ ∃ σ' e', Step σ e σ' e' := by
  intro σ Δ ctx Γ e τ hctx hΓ hInv h
  revert hctx hΓ hInv
  induction h with
  | lift _ _ hT =>
      intro hctx hΓ _
      subst hctx; subst hΓ
      rcases Morph.Proofs.TypeSoundness.progress (σ := σ) hT with hv | ⟨e', hs⟩
      · exact Or.inl hv
      · exact Or.inr ⟨σ, e', hs⟩
  | lit_val _ _ _ => intro _ _ _; exact Or.inl (IsValue.lit _)
  | refLoad _ _ _ hΔ =>
      intro _ _ hInv
      obtain ⟨v, hload⟩ := load_ok hInv hΔ
      exact Or.inr ⟨σ, .lit v, Step.ref_load_done σ _ _ v hload⟩
  | refLoad_cong _ _ _ hE ih =>
      intro hctx hΓ hInv
      subst hctx; subst hΓ
      rcases ih rfl rfl hInv with hv | ⟨_, e', hs⟩
      · rcases canonical_refS hv hE with ⟨l, hl, hΔ⟩ | ⟨e', he, hvi⟩
        · rw [hl]
          obtain ⟨v, hload⟩ := load_ok hInv hΔ
          exact Or.inr ⟨σ, .lit v, Step.ref_load_done σ l _ v hload⟩
        · rw [he]
          exact Or.inr ⟨σ, _, Step.ref_load_eval σ e' _ _ hvi⟩
      · obtain ⟨rfl⟩ := ref_typed_step_preserves hE rfl hs
        exact Or.inr ⟨σ, .refLoad e', Step.ref_load_step σ _ e' hs⟩
  | refStore _ _ _ _ hΔ _ _ =>
      intro _ _ hInv
      obtain ⟨σ', hstore⟩ := store_ok hInv hΔ
      exact Or.inr ⟨σ', .lit .unit, Step.ref_store_done σ _ _ _ σ' hstore⟩
  | refStore_cong _ _ _ _ hE _ hcap ihE =>
      intro hctx hΓ hInv
      subst hctx; subst hΓ
      rcases ihE rfl rfl hInv with hv | ⟨_, e', hs⟩
      · rcases canonical_refS hv hE with ⟨l, hl, hΔ⟩ | ⟨e', he, hvi⟩
        · rw [hl]
          obtain ⟨σ', hstore⟩ := store_ok hInv hΔ
          exact Or.inr ⟨σ', .lit .unit, Step.ref_store_done σ l _ _ σ' hstore⟩
        · rw [he]
          exact Or.inr ⟨σ, .lit .unit, Step.ref_store_eval σ e' _ _ _ hvi (IsValue.lit _) hcap⟩
      · obtain ⟨rfl⟩ := ref_typed_step_preserves hE rfl hs
        exact Or.inr ⟨σ, .refStore e' (.lit _) _, Step.ref_store_step_arr σ _ e' _ _ hs⟩
  | refFree _ _ hΔ =>
      intro _ _ hInv
      obtain ⟨σ', hfree⟩ := free_ok hInv hΔ
      exact Or.inr ⟨σ', .lit .unit, Step.ref_free_done σ _ σ' hfree⟩
  | refFree_cong _ _ hE ih =>
      intro hctx hΓ hInv
      subst hctx; subst hΓ
      rcases ih rfl rfl hInv with hv | ⟨_, e', hs⟩
      · rcases canonical_refS hv hE with ⟨l, hl, hΔ⟩ | ⟨e', he, hvi⟩
        · rw [hl]
          obtain ⟨σ', hfree⟩ := free_ok hInv hΔ
          exact Or.inr ⟨σ', .lit .unit, Step.ref_free_done σ l σ' hfree⟩
        · rw [he]
          exact Or.inr ⟨σ, .lit .unit, Step.ref_free_eval σ e' _ hvi⟩
      · obtain ⟨rfl⟩ := ref_typed_step_preserves hE rfl hs
        exact Or.inr ⟨σ, .refFree e', Step.ref_free_step σ _ e' hs⟩
  | refCreate _ _ _ _ => intro _ _ _; exact Or.inl (IsValue.refCreate (.lit _) _ _ (IsValue.lit _))
  | refCast loc _ cap' _ hΔ _ _ =>
      intro _ _ hInv
      obtain ⟨v, hload⟩ := load_ok hInv hΔ
      exact Or.inr ⟨σ, .lit (.loc loc), Step.ref_cast_done σ loc cap' _ v hload⟩
  | refCast_cong _ _ _ _ hE _ _ ih =>
      intro hctx hΓ hInv
      subst hctx; subst hΓ
      rcases ih rfl rfl hInv with hv | ⟨_, e', hs⟩
      · rcases canonical_refS hv hE with ⟨l, hl, hΔ⟩ | ⟨e₀, he, hvi⟩
        · rw [hl]
          obtain ⟨v, hload⟩ := load_ok hInv hΔ
          exact Or.inr ⟨σ, .lit (.loc l), Step.ref_cast_done σ l _ _ v hload⟩
        · rw [he]
          exact Or.inr ⟨σ, .refCreate e₀ _ _, Step.ref_cast_eval σ e₀ _ _ _ hvi⟩
      · obtain ⟨rfl⟩ := ref_typed_step_preserves hE rfl hs
        exact Or.inr ⟨σ, .refCast e' _, Step.ref_cast_step σ _ e' _ hs⟩

/-- A well-typed program is a value or it steps (closed programs). -/
theorem progressS {σ : Store} {Δ : StoreTyp} {e : Expr} {τ : Typ}
    (hInv : StoreInv σ Δ) (h : HasTypeS Δ [] [] e τ) :
    IsValue e ∨ ∃ σ' e', Step σ e σ' e' :=
  progressS_gen rfl rfl hInv h

/-! ## Preservation

The induction hypothesis is stated in two parts:

* for a step that does **not** change the store, the store typing may only
  change by a `SafeCast` re-declaration — a capability cast rewrites the *type*
  of a location value without touching the store — and every value typing under
  the old store typing remains valid under the new one (this is what makes the
  value payload of a `refStore_cong` typable again);
* in general, some store typing works for the new store.

-/

set_option maxHeartbeats 1000000 in
/-- Stepping a well-typed program preserves its type *and* the store invariant.
    The store typing is adapted to the new store: store-changing rules modify it
    (a free forgets the location, a cast re-declares its capability), and a
    store-preserving cast step re-declares the typed location's capability. -/
theorem preservationS_gen : ∀ {σ : Store} {Δ : StoreTyp} {ctx : List Typ} {Γ : TypEnv}
    {e : Expr} {τ : Typ},
    ctx = [] → Γ = [] → StoreInv σ Δ → HasTypeS Δ ctx Γ e τ →
      ∀ {σ' : Store} {e' : Expr}, Step σ e σ' e' →
        (∀ _hs : σ' = σ, ∃ Δ₂ : StoreTyp, StoreInv σ Δ₂ ∧ HasTypeS Δ₂ ctx Γ e' τ ∧
          ∀ {v' : Value} {t' : Typ}, ValueType Δ v' t' → ValueType Δ₂ v' t') ∧
        ∃ Δ', StoreInv σ' Δ' ∧ HasTypeS Δ' ctx Γ e' τ := by
  intro σ Δ ctx Γ e τ hctx hΓ hInv h
  revert hctx hΓ hInv
  induction h with
  | lift _ _ hT =>
      intro hctx hΓ hInv σ' e' hStep
      subst hctx; subst hΓ
      obtain ⟨rfl, hT'⟩ := lift_step hT hStep
      refine ⟨fun _ => ⟨Δ, hInv, .lift _ _ _ _ _ hT', id⟩,
        ⟨Δ, hInv, .lift _ _ _ _ _ hT'⟩⟩
  | lit_val _ _ _ =>
      intro _ _ _ σ' e' hStep
      exact False.elim (not_step_lit _ _ _ _ hStep)
  | refLoad _ _ _ hΔ =>
      intro hctx hΓ hInv σ' e' hStep
      cases hStep with
      | ref_load_done _ _ _ _ =>
          have heq := load_type_eq hInv.1 hΔ (by assumption)
          obtain ⟨_, hv⟩ := storeTyped_of_load hInv.1 (by assumption)
          rw [heq] at hv
          refine ⟨fun _ => ⟨Δ, hInv, .lit_val _ _ _ _ _ hv, id⟩,
            ⟨Δ, hInv, .lit_val _ _ _ _ _ hv⟩⟩
      | ref_load_step _ _ _ =>
          exact False.elim (not_step_lit _ _ _ _ (by assumption))
  | refLoad_cong _ _ _ hE ih =>
      intro hctx hΓ hInv σ' e' hStep
      cases hStep with
      | ref_load_step _ _ _ =>
          obtain ⟨hf, _⟩ := ih hctx hΓ hInv (by assumption)
          obtain ⟨Δ₂, hInv₂, hT, htr⟩ := hf rfl
          exact ⟨fun _ => ⟨Δ₂, hInv₂, .refLoad_cong _ _ _ _ _ _ hT, htr⟩,
            ⟨Δ₂, hInv₂, .refLoad_cong _ _ _ _ _ _ hT⟩⟩
      | ref_load_eval _ _ _ _ =>
          refine ⟨fun _ => ⟨Δ, hInv, refCreate_typed_at_ref hE, id⟩,
            ⟨Δ, hInv, refCreate_typed_at_ref hE⟩⟩
      | ref_load_done _ _ _ _ =>
          have heq := load_type_eq hInv.1 (hasTypeS_lit_loc_ref' hE) (by assumption)
          obtain ⟨_, hv⟩ := storeTyped_of_load hInv.1 (by assumption)
          rw [heq] at hv
          refine ⟨fun _ => ⟨Δ, hInv, .lit_val _ _ _ _ _ hv, id⟩,
            ⟨Δ, hInv, .lit_val _ _ _ _ _ hv⟩⟩
  | refStore _ _ _ _ hΔ hv _ =>
      intro hctx hΓ hInv σ' e' hStep
      cases hStep with
      | ref_store_done _ _ _ _ _ =>
          exact ⟨fun _ => ⟨Δ, hInv, .lit_val _ _ _ _ _ (.unit _), id⟩,
            ⟨Δ, store_preserves_inv hInv hv hΔ (by assumption), .lit_val _ _ _ _ _ (.unit _)⟩⟩
      | ref_store_step_arr _ _ _ _ _ =>
          exact False.elim (not_step_lit _ _ _ _ (by assumption))
      | ref_store_step_val _ _ _ _ _ _ =>
          exact False.elim (not_step_lit _ _ _ _ (by assumption))
  | refStore_cong _ _ _ _ hE hv _ ih =>
      intro hctx hΓ hInv σ' e' hStep
      cases hStep with
      | ref_store_step_arr _ _ _ _ _ =>
          obtain ⟨hf, _⟩ := ih hctx hΓ hInv (by assumption)
          obtain ⟨Δ₂, hInv₂, hT, htr⟩ := hf rfl
          exact ⟨fun _ => ⟨Δ₂, hInv₂,
              .refStore_cong _ _ _ _ _ _ _ hT (htr (by assumption)) (by assumption), htr⟩,
            ⟨Δ₂, hInv₂,
              .refStore_cong _ _ _ _ _ _ _ hT (htr (by assumption)) (by assumption)⟩⟩
      | ref_store_step_val _ _ _ _ _ _ =>
          exact False.elim (not_step_lit _ _ _ _ (by assumption))
      | ref_store_eval _ _ _ _ _ _ =>
          exact ⟨fun _ => ⟨Δ, hInv, .lit_val _ _ _ _ _ (.unit _), id⟩,
            ⟨Δ, hInv, .lit_val _ _ _ _ _ (.unit _)⟩⟩
      | ref_store_done _ _ _ _ _ =>
          exact ⟨fun _ => ⟨Δ, hInv, .lit_val _ _ _ _ _ (.unit _), id⟩,
            ⟨Δ, store_preserves_inv hInv (by assumption : ValueType Δ _ _)
              (hasTypeS_lit_loc_ref' hE) (by assumption), .lit_val _ _ _ _ _ (.unit _)⟩⟩
  | refFree _ _ hΔ =>
      intro hctx hΓ hInv σ' e' hStep
      cases hStep with
      | ref_free_done _ _ _ =>
          exact ⟨fun _ => ⟨Δ, hInv, .lit_val _ _ _ _ _ (.unit _), id⟩,
            ⟨StoreTyp.erase Δ _, free_invalidates_inv hInv hΔ (by assumption),
              .lit_val _ _ _ _ _ (.unit _)⟩⟩
      | ref_free_step _ _ _ =>
          exact False.elim (not_step_lit _ _ _ _ (by assumption))
  | refFree_cong _ _ hE ih =>
      intro hctx hΓ hInv σ' e' hStep
      cases hStep with
      | ref_free_step _ _ _ =>
          obtain ⟨hf, _⟩ := ih hctx hΓ hInv (by assumption)
          obtain ⟨Δ₂, hInv₂, hT, htr⟩ := hf rfl
          exact ⟨fun _ => ⟨Δ₂, hInv₂, .refFree_cong _ _ _ _ _ hT, htr⟩,
            ⟨Δ₂, hInv₂, .refFree_cong _ _ _ _ _ hT⟩⟩
      | ref_free_eval _ _ _ =>
          exact ⟨fun _ => ⟨Δ, hInv, .lit_val _ _ _ _ _ (.unit _), id⟩,
            ⟨Δ, hInv, .lit_val _ _ _ _ _ (.unit _)⟩⟩
      | ref_free_done _ _ _ =>
          exact ⟨fun _ => ⟨Δ, hInv, .lit_val _ _ _ _ _ (.unit _), id⟩,
            ⟨StoreTyp.erase Δ _, free_invalidates_inv hInv (hasTypeS_lit_loc_ref' hE)
              (by assumption), .lit_val _ _ _ _ _ (.unit _)⟩⟩
  | refCreate _ _ _ _ =>
      intro _ _ _ σ' e' hStep
      cases hStep with
      | ref_create_step _ _ _ _ _ =>
          exact False.elim (not_step_lit _ _ _ _ (by assumption))
  | refCast loc _ cap' τ hΔ hsc hne =>
      intro hctx hΓ hInv σ' e' hStep
      cases hStep with
      | ref_cast_done _ _ _ _ _ =>
          have hvRes : ValueType (StoreTyp.cast Δ loc cap' τ) (Value.loc loc)
              (.refType cap' τ) :=
            ValueType.loc _ _ _ _ (by simp) hne
          refine ⟨fun _ => ⟨StoreTyp.cast Δ loc cap' τ, cast_preserves_inv hInv hΔ hsc,
              .lit_val _ _ _ _ _ hvRes, @fun _ _ hv' => valueType_cast_stable hv' hΔ hsc⟩,
            ⟨StoreTyp.cast Δ loc cap' τ, cast_preserves_inv hInv hΔ hsc,
              .lit_val _ _ _ _ _ hvRes⟩⟩
      | ref_cast_step _ _ _ _ =>
          exact False.elim (not_step_lit _ _ _ _ (by assumption))
  | refCast_cong _ cap cap' τ hE hsc hne ih =>
      intro hctx hΓ hInv σ' e' hStep
      cases hStep with
      | ref_cast_step _ _ _ _ =>
          obtain ⟨hf, _⟩ := ih hctx hΓ hInv (by assumption)
          obtain ⟨Δ₂, hInv₂, hT, htr⟩ := hf rfl
          exact ⟨fun _ => ⟨Δ₂, hInv₂, .refCast_cong _ _ _ _ _ _ _ hT hsc hne, htr⟩,
            ⟨Δ₂, hInv₂, .refCast_cong _ _ _ _ _ _ _ hT hsc hne⟩⟩
      | ref_cast_done l _ _ _ _ =>
          have hΔl : Δ l = some (.refType cap τ) := hasTypeS_lit_loc_ref' hE
          have hvRes : ValueType (StoreTyp.cast Δ l cap' τ) (Value.loc l)
              (.refType cap' τ) :=
            ValueType.loc _ _ _ _ (by simp) hne
          refine ⟨fun _ => ⟨StoreTyp.cast Δ l cap' τ, cast_preserves_inv hInv hΔl hsc,
              .lit_val _ _ _ _ _ hvRes, @fun _ _ hv' => valueType_cast_stable hv' hΔl hsc⟩,
            ⟨StoreTyp.cast Δ l cap' τ, cast_preserves_inv hInv hΔl hsc,
              .lit_val _ _ _ _ _ hvRes⟩⟩
      | ref_cast_eval e₀ cap₀ τ₀ _ =>
          have hRes : HasTypeS Δ ctx Γ (Expr.refCreate e₀ cap' τ₀) (.refType cap' τ) := by
            cases hE with
            | lift _ _ hT =>
                cases hT with
                | refCreate_type _ _ _ _ _ hP =>
                    exact .lift _ _ _ _ _ (HasType.refCreate_type _ _ _ _ _ hP)
            | refCreate _ _ _ hLit =>
                exact .refCreate _ _ _ _ _ _ hLit
          exact ⟨fun _ => ⟨Δ, hInv, hRes, id⟩,
            ⟨Δ, hInv, hRes⟩⟩

/-- Stepping a well-typed program preserves its type and the store invariant. -/
theorem preservationS {σ : Store} {Δ : StoreTyp} {e e' : Expr} {τ : Typ}
    (hInv : StoreInv σ Δ) (h : HasTypeS Δ [] [] e τ) (hStep : Step σ e σ' e') :
    ∃ Δ', StoreInv σ' Δ' ∧ HasTypeS Δ' [] [] e' τ :=
  (preservationS_gen rfl rfl hInv h hStep).2



end Morph.Specs.TypeSystem
