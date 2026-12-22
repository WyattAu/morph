/- Copyright 2024-2025 The Morph Project Authors
SPDX-License-Identifier: Apache-2.0 -/

import Morph.Store
import Morph.Semantics
import Morph.Specs.TypeSystem.Spec
import Morph.Specs.TypeSystem.InferenceSound
import Morph.Proofs.TypeSoundness.Progress
import Morph.Proofs.TypeSoundness.Preservation

/-!
# Store-Aware Typing and Memory Safety (Phase 1d)

`HasType ctx Γ e τ` (ADR-010) types the *program*: it says nothing about the
store, so it cannot type a location value (`.lit (.loc l)`) and it cannot
constrain a dereference to a live location.

This module adds the store-aware layer:

- `HasTypeS Δ ctx Γ e τ` extends ordinary typing with the store typing `Δ`
  (`Morph.StoreTyp`, see `Morph/Store.lean`), so location values become typable
  and heap operations are restricted to *declared* locations.
- `StoreInv σ Δ` (`Morph.Store`) is the invariant threaded through the two
  theorems below: allocated ⇒ declared and typed, declared ⇒ allocated and live.
- `progressS` / `preservationS` carry `Step : Store → Expr → Store → Expr → Prop`
  and give, respectively, "a well-typed program never gets stuck" and "the store
  invariant and the typing are restored after a step".
- The `safety_*` corollaries state the actual memory-safety properties: no
  well-typed load/store/free gets stuck, and a freed location can never be
  dereferenced again.

## Deviations from the plain Phase 1d sketch (and why)

1. **`StoreInv` rather than `StoreTyped` in the hypotheses of `progressS`,
   `preservationS` and the safety corollaries.** `StoreTyped` is one-sided
   ("allocated ⇒ declared"). Dereferencing a *declared* location may still get
   stuck when nothing is allocated there: take `σ.heap = fun _ => none`,
   `σ.freed = []`, `Δ l = some (.refType cap τ)` — `StoreTyped` holds, yet
   `.refLoad (.lit (.loc l))` steps to nothing. So the theorems take the
   two-sided `StoreInv` (`StoreTyped` + declared ⇒ allocated), which is what
   makes `load_ok` / `store_ok` / `free_ok` provable.

2. **`HasTypeS.refStore_cong` takes a `ValueType`, not a `HasTypeS`, for the
   stored value.** With a `HasTypeS` premise the rule is unsound: `HasType` types
   `.lit (.some v)` at `.optionType τ` for *any* `v` (including `.undef`), and
   `Step.ref_store_done` would then write an untyped value into the heap, so no
   sound invariant could be maintained.

3. **`ValueType.loc` requires `cap ≠ .iso`** (`Morph/Store.lean`). An `iso`
   reference is uniquely owned and must not be storable in a heap cell; without
   this guard a live cell could hold a pointer to the location being freed and
   `free_invalidates_typed` would be false. `noLocValue_of_iso` turns the guard
   into "no live cell points at an `iso` location", which is exactly what makes
   freeing sound. `HasTypeS.refFree` still hands out `iso` references.

4. **`HasTypeS.refCreate_cong` is dropped.** With an unconstrained payload it is
   not preserved: `Step.ref_create_step` turns `.refCreate e cap τ` into
   `.refCreate e' cap τ` for an arbitrary `e'`, which a rule requiring
   `IsValue e` cannot type again (a `.tuple_` of values may step to a different
   `.tuple_`, and proving the element-wise value invariant would need a mutual
   induction over the list-valued semantics). `HasTypeS.refCreate` already covers
   creating a reference from a literal value, which is all the semantics needs.

5. `HasTypeS` is stated for a general `ctx`/`Γ`, while `progressS` and
   `preservationS` are stated for closed programs (`[] []`), mirroring `progress`
   and `preservation` in `Morph.Proofs.TypeSoundness`.

6. **Capability casts (ADR-010 amendment, Loop 3).** In the ADR-010 store model
   the capability of a reference lives only in the store typing `Δ` — the heap
   cell holds the *pointee* type and value, neither of which a cast changes —
   so every `refCast` step rule keeps the store unchanged and the cast is a
   re-declaration `StoreTyp.cast Δ loc cap' τ`. Consequences:

   * The `SafeCast` deny matrix cannot appear in the step rule (a `Step` rule
     cannot name the source capability without `Δ`); it is enforced here, in
     the typing rules `refCast` / `refCast_cong`, via the declared source
     capability, which `hasTypeS_lit_loc_ref'` pins down once the inner
     expression reduces to a location value.
   * The result capability must satisfy `cap' ≠ .iso`: the step result is a
     location value `.lit (.loc l)`, and `ValueType.loc` types location values
     only at non-`iso` reference types (deviation 3). So `refl_iso` casts are
     rejected at typing — an `iso`-cast result would be untypable.
   * `cast_preserves_inv` (`Morph.Store`) is where uniqueness does the work:
     for an `iso` source, `noLocValue_of_iso` guarantees no live cell holds a
     pointer to the cast location, so no other cell's value typing consults
     the changed entry; for a reflexive cast the store typing is unchanged.
-/

namespace Morph.Specs.TypeSystem

open Morph.Core
open Morph.Syntax
open Morph.Semantics

/-! ## Store-Aware Typing Judgment

`HasTypeS Δ ctx Γ e τ` extends `HasType ctx Γ e τ` with the store typing `Δ`:

- `lit_val` types a *value* literal by `ValueType`, which covers location
  values (`.lit (.loc l)`) as soon as `Δ l = some (.refType cap τ)`.
- `refLoad` / `refStore` / `refFree` are only available for locations declared
  in `Δ`, so a well-typed program can never mention a dangling location.
- `refFree` additionally requires the `iso` capability (only a unique reference
  may be consumed); `refStore` requires `cap ≠ .val` (an immutable reference
  cannot be mutated through).
-/

inductive HasTypeS : StoreTyp → List Typ → TypEnv → Morph.Syntax.Expr → Morph.Core.Typ → Prop where
  /-- Anything typable without the store is typable with it. -/
  | lift : ∀ Δ bvs Γ e τ, HasType bvs Γ e τ → HasTypeS Δ bvs Γ e τ
  /-- Value literals, including location values. -/
  | lit_val : ∀ Δ ctx Γ v τ, ValueType Δ v τ → HasTypeS Δ ctx Γ (.lit v) τ
  /-- Dereferencing a declared location. -/
  | refLoad : ∀ Δ ctx Γ loc cap τ,
      Δ loc = some (.refType cap τ) →
      HasTypeS Δ ctx Γ (.refLoad (.lit (.loc loc))) τ
  | refLoad_cong : ∀ Δ ctx Γ e cap τ,
      HasTypeS Δ ctx Γ e (.refType cap τ) →
      HasTypeS Δ ctx Γ (.refLoad e) τ
  /-- Writing through a mutable (non-`val`) reference. -/
  | refStore : ∀ Δ ctx Γ loc v cap τ,
      Δ loc = some (.refType cap τ) →
      ValueType Δ v τ →
      cap ≠ .val →
      HasTypeS Δ ctx Γ (.refStore (.lit (.loc loc)) (.lit v) τ) .unitType
  | refStore_cong : ∀ Δ ctx Γ e v cap τ,
      HasTypeS Δ ctx Γ e (.refType cap τ) →
      ValueType Δ v τ →
      cap ≠ .val →
      HasTypeS Δ ctx Γ (.refStore e (.lit v) τ) .unitType
  /-- Consuming a unique (`iso`) reference. -/
  | refFree : ∀ Δ ctx Γ loc τ,
      Δ loc = some (.refType .iso τ) →
      HasTypeS Δ ctx Γ (.refFree (.lit (.loc loc))) .unitType
  | refFree_cong : ∀ Δ ctx Γ e τ,
      HasTypeS Δ ctx Γ e (.refType .iso τ) →
      HasTypeS Δ ctx Γ (.refFree e) .unitType
  /-- Creating a reference (a value: it does not touch the store). -/
  | refCreate : ∀ Δ ctx Γ v cap τ,
      HasTypeS Δ ctx Γ (.lit v) τ →
      HasTypeS Δ ctx Γ (.refCreate (.lit v) cap τ) (.refType cap τ)
  /-- Capability cast of a declared location (ADR-010 amendment): the deny
      matrix `SafeCast` guards the transition, and the result capability must
      be a storable reference (`≠ .iso`, mirroring `ValueType.loc`). -/
  | refCast : ∀ Δ ctx Γ loc cap cap' τ,
      Δ loc = some (.refType cap τ) →
      SafeCast cap cap' →
      cap' ≠ .iso →
      HasTypeS Δ ctx Γ (.refCast (.lit (.loc loc)) cap') (.refType cap' τ)
  /-- Congruence: casting an expression already typed at a reference type. The
      `SafeCast` premise records the deny matrix at the typing level, against
      the *declared* source capability. -/
  | refCast_cong : ∀ Δ ctx Γ e cap cap' τ,
      HasTypeS Δ ctx Γ e (.refType cap τ) →
      SafeCast cap cap' →
      cap' ≠ .iso →
      HasTypeS Δ ctx Γ (.refCast e cap') (.refType cap' τ)

/-! ## Syntactic Facts

`HasType` cannot type a location value and `IsValue` cannot hold a heap
operation, so ordinary typing never reaches the store-changing rules. -/

theorem not_step_lit (σ σ' : Store) (v : Value) (e' : Expr) :
    ¬ Step σ (.lit v) σ' e' := by
  intro h
  cases h

theorem not_hasType_loc {bvs : List Typ} {Γ : TypEnv} {l : Loc} {τ : Typ} :
    ¬ HasType bvs Γ (.lit (.loc l)) τ := by
  intro h
  cases h

theorem not_isValue_refLoad (e : Expr) : ¬ IsValue (.refLoad e) := by
  intro h
  cases h

theorem not_isValue_refStore (e v : Expr) (τ : Typ) : ¬ IsValue (.refStore e v τ) := by
  intro h
  cases h

theorem not_isValue_refFree (e : Expr) : ¬ IsValue (.refFree e) := by
  intro h
  cases h

theorem not_isValue_refCast (e : Expr) (cap' : Capability) : ¬ IsValue (.refCast e cap') := by
  intro h
  cases h

theorem not_hasType_refCast {bvs : List Typ} {Γ : TypEnv} {e : Expr} {cap' : Capability}
    {τ : Typ} :
    ¬ HasType bvs Γ (.refCast e cap') τ := by
  intro h
  cases h

theorem not_hasType_refLoadLit {bvs : List Typ} {Γ : TypEnv} {l : Loc} {τ : Typ} :
    ¬ HasType bvs Γ (.refLoad (.lit (.loc l))) τ := by
  intro h
  cases h with
  | refLoad_type _ _ _ _ _ hE => exact not_hasType_loc hE

theorem not_hasType_refStoreLit {bvs : List Typ} {Γ : TypEnv} {l : Loc} {v : Expr} {τ : Typ}
    {τ' : Typ} : ¬ HasType bvs Γ (.refStore (.lit (.loc l)) v τ) τ' := by
  intro h
  cases h with
  | refStore_type _ _ _ _ _ _ hE _ => exact not_hasType_loc hE

theorem not_hasType_refFreeLit {bvs : List Typ} {Γ : TypEnv} {l : Loc} {τ' : Typ} :
    ¬ HasType bvs Γ (.refFree (.lit (.loc l))) τ' := by
  intro h
  cases h with
  | refFree_type _ _ _ _ hE => exact not_hasType_loc hE

/-- Ordinary typing cannot give a function a reference type. -/
theorem not_hasType_lam_ref {n : Nat} {body : Expr} {cap : Capability} {τ : Typ} :
    ¬ HasType [] [] (.lam n body) (.refType cap τ) := by
  intro h
  cases h

/-- Ordinary typing cannot give `none_` a reference type. -/
theorem not_hasType_none__ref {cap : Capability} {τ : Typ} :
    ¬ HasType [] [] .none_ (.refType cap τ) := by
  intro h
  cases h

/-- Ordinary typing cannot give `ok_ e` a reference type. -/
theorem not_hasType_ok__ref {e : Expr} {cap : Capability} {τ : Typ} :
    ¬ HasType [] [] (.ok_ e) (.refType cap τ) := by
  intro h
  cases h

/-- Ordinary typing cannot give `err_ e` a reference type. -/
theorem not_hasType_err__ref {e : Expr} {cap : Capability} {τ : Typ} :
    ¬ HasType [] [] (.err_ e) (.refType cap τ) := by
  intro h
  cases h

/-- Ordinary typing cannot give `some_ e` a reference type. -/
theorem not_hasType_some__ref {e : Expr} {cap : Capability} {τ : Typ} :
    ¬ HasType [] [] (.some_ e) (.refType cap τ) := by
  intro h
  cases h

/-- Ordinary typing cannot give a tuple a reference type. -/
theorem not_hasType_tuple__ref {elems : List Expr} {cap : Capability} {τ : Typ} :
    ¬ HasType [] [] (.tuple_ elems) (.refType cap τ) := by
  intro h
  cases h

/-- Ordinary typing cannot give an array literal a reference type. -/
theorem not_hasType_arrayLit_ref {elems : List Expr} {cap : Capability} {τ : Typ} :
    ¬ HasType [] [] (.arrayLit elems) (.refType cap τ) := by
  intro h
  cases h

/-- Ordinary typing cannot give a value literal a reference type. -/
theorem not_hasType_lit_ref {v : Value} {cap : Capability} {τ : Typ} :
    ¬ HasType [] [] (.lit v) (.refType cap τ) := by
  intro h
  cases h

/-! ## Inversion Lemmas -/

/-- A location value is typable at `.refType cap τ` only if the location is
    declared in `Δ`. -/
theorem hasTypeS_lit_loc_ref {Δ : StoreTyp} {ctx : List Typ} {Γ : TypEnv} {l : Loc}
    {cap : Capability} {τ : Typ} (h : HasTypeS Δ ctx Γ (.lit (.loc l)) (.refType cap τ)) :
    Δ l = some (.refType cap τ) := by
  cases h
  · exact False.elim (not_hasType_loc (by assumption))
  · exact valueType_loc_iff (by assumption)

/-- A dereference of a literal location is typable only if the location is
    declared in `Δ`. -/
theorem hasTypeS_refLoad_loc {Δ : StoreTyp} {ctx : List Typ} {Γ : TypEnv} {l : Loc} {τ : Typ}
    (h : HasTypeS Δ ctx Γ (.refLoad (.lit (.loc l))) τ) :
    ∃ cap, Δ l = some (.refType cap τ) := by
  cases h
  · exact False.elim (not_hasType_refLoadLit (by assumption))
  · exact ⟨_, by assumption⟩
  · exact ⟨_, hasTypeS_lit_loc_ref (by assumption)⟩

/-- A `refFree` of a literal location is typable only if the location is declared
    with the `iso` capability (the only capability that may be consumed). -/
theorem hasTypeS_refFree_iso {Δ : StoreTyp} {ctx : List Typ} {Γ : TypEnv} {l : Loc}
    (h : HasTypeS Δ ctx Γ (.refFree (.lit (.loc l))) .unitType) :
    ∃ τ, Δ l = some (.refType .iso τ) := by
  cases h
  · exact False.elim (not_hasType_refFreeLit
      (by assumption : HasType _ _ (.refFree (.lit (.loc l))) _))
  · exact ⟨_, by assumption⟩
  · exact ⟨_, hasTypeS_lit_loc_ref (by assumption)⟩

/-- The payload of a `refCreate` expression is typable at the pointee type. -/
theorem refCreate_inner_typed {Δ : StoreTyp} {ctx : List Typ} {Γ : TypEnv} {e : Expr}
    {cap : Capability} {τ : Typ} (h : HasTypeS Δ ctx Γ (.refCreate e cap τ) (.refType cap τ)) :
    HasTypeS Δ ctx Γ e τ := by
  cases h
  · have hT : HasType ctx Γ (Expr.refCreate e cap τ) (.refType cap τ) := by assumption
    cases hT
    exact .lift _ _ _ _ _ (by assumption)
  · exact by assumption

/-- Inversion for a location value: `.lit (.loc l)` can only be typable at a
    reference type, and then `Δ` must declare `l` with that very type. Stated
    with a `match` on the result type so that it applies without case-splitting
    the caller. -/
theorem hasTypeS_lit_loc_ref' {Δ : StoreTyp} {ctx : List Typ} {Γ : TypEnv} {l : Loc} {t : Typ}
    (h : HasTypeS Δ ctx Γ (.lit (.loc l)) t) :
    match t with
    | .refType cap τ => Δ l = some (.refType cap τ)
    | _ => True := by
  cases h with
  | lift _ _ hT => exact False.elim (not_hasType_loc hT)
  | lit_val _ _ hv =>
      cases hv with
      | loc _ _ _ hΔ _ => exact hΔ

/-- Typing inversion for a `refCreate` expression typed at a reference type: the
    payload is typable at the pointee type (the `refCreate` rules force the
    annotation and the result type to agree). -/
theorem refCreate_typed_at_ref {Δ : StoreTyp} {ctx : List Typ} {Γ : TypEnv} {e : Expr}
    {cap : Capability} {τ : Typ} {cap' : Capability} {τ' : Typ}
    (h : HasTypeS Δ ctx Γ (.refCreate e cap τ) (.refType cap' τ')) :
    HasTypeS Δ ctx Γ e τ' := by
  cases h with
  | lift _ _ hT =>
      cases hT
      exact .lift _ _ _ _ _ (by assumption)
  | refCreate _ _ _ _ => exact by assumption

/-- A reference value is either a location value or a `refCreate` (in which case
    the inner expression is a value). -/
theorem canonical_refS {Δ : StoreTyp} {cap : Capability} {τ : Typ} {e : Expr}
    (hv : IsValue e) (ht : HasTypeS Δ [] [] e (.refType cap τ)) :
    (∃ l, e = .lit (.loc l) ∧ Δ l = some (.refType cap τ))
      ∨ (∃ e', e = .refCreate e' cap τ ∧ IsValue e') := by
  cases hv with
  | lit v =>
      cases ht
      · exact absurd (by assumption) not_hasType_lit_ref
      · cases (by assumption : ValueType Δ v (.refType cap τ))
        exact Or.inl ⟨_, rfl, by assumption⟩
  | lam n body =>
      cases ht
      exact absurd (by assumption) not_hasType_lam_ref
  | none_ =>
      cases ht
      exact absurd (by assumption) not_hasType_none__ref
  | err_ e he =>
      cases ht
      exact absurd (by assumption) not_hasType_err__ref
  | ok_ e he =>
      cases ht
      exact absurd (by assumption) not_hasType_ok__ref
  | some_ e he =>
      cases ht
      exact absurd (by assumption) not_hasType_some__ref
  | tuple_ elems hvs =>
      cases ht
      exact absurd (by assumption) not_hasType_tuple__ref
  | array_ elems hvs =>
      cases ht
      exact absurd (by assumption) not_hasType_arrayLit_ref
  | refCreate e cap τ hv' =>
      cases ht
      · cases (by assumption : HasType _ _ _ _)
        exact Or.inr ⟨_, rfl, hv'⟩
      · exact Or.inr ⟨_, rfl, IsValue.lit _⟩


end Morph.Specs.TypeSystem
