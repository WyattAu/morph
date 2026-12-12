/- Copyright 2024-2025 The Morph Project Authors
SPDX-License-Identifier: Apache-2.0 -/

import Morph.Frontend.HIRLower
import Morph.StoreEval

/-!
# FirstOrder is ref-free

`HIRLower.FirstOrder` (the preservation theorem's fragment) contains no
store-touching constructors. The mutual induction on the FirstOrder
derivation, with the block-list and arm-list helpers, proves
`hasRef e = false` — which makes `Interp.storeStep`'s intercept never fire
on the fragment, and `evalWithStore` agree with the pure evaluator.

This module exists separately from `HIRLower` to avoid dragging
`Morph.Memory`'s `Block` into `HIRLower`'s namespace (the transitive
import would shadow `Morph.MIR.Block` downstream).
-/

namespace Morph.Frontend.HIRNoRef

open Morph.Frontend.HIRLower Morph.Core Morph.HIR

/-- A list whose elements are all ref-free has no refs. -/
theorem hasRefList_false (es : List Syntax.Expr)
    (h : ∀ e ∈ es, Morph.StoreEval.hasRef e = false) :
    Morph.StoreEval.hasRefList es = false := by
  induction es with
  | nil => rfl
  | cons a as ih =>
      simp only [Morph.StoreEval.hasRefList,
        h a (List.mem_cons.mpr (Or.inl rfl))]
      exact ih (fun e hm => h e (List.mem_cons_of_mem _ hm))

/-- A match's arms whose bodies are all ref-free has no refs. -/
theorem hasRefBranches_false (arms : List (Syntax.Pattern × Syntax.Expr))
    (h : ∀ (p : Syntax.Pattern) (b : Syntax.Expr), (p, b) ∈ arms →
        Morph.StoreEval.hasRef b = false) :
    Morph.StoreEval.hasRefBranches arms = false := by
  induction arms with
  | nil => rfl
  | cons arm as ih =>
      obtain ⟨p, b⟩ := arm
      simp only [Morph.StoreEval.hasRefBranches,
        h p b (List.mem_cons.mpr (Or.inl rfl))]
      exact ih (fun p' b' hm => h p' b' (List.mem_cons_of_mem _ hm))

/-- A FirstOrder expression contains no store-touching constructor:
induction on the FirstOrder derivation. -/
theorem firstOrder_no_ref : ∀ (e : Syntax.Expr) (d : Nat),
    FirstOrder e → Morph.StoreEval.hasRef e = false := by
  intro e d h
  induction h with
  | lit v => rfl
  | bvar n => rfl
  | fvar x => rfl
  | unop op e' _ ih =>
      simp [Morph.StoreEval.hasRef, ih]
  | binop op a b _ _ iha ihb =>
      simp [Morph.StoreEval.hasRef, iha, ihb]
  | let_ init body _ _ ihi ihb =>
      simp [Morph.StoreEval.hasRef, ihi, ihb]
  | ifThenElse c t f _ _ _ ihc iht ihf =>
      simp [Morph.StoreEval.hasRef, ihc, iht, ihf]
  | block es hmem ih =>
      exact hasRefList_false es (fun e hm => ih e hm)
  | field_ e' name _ ih =>
      simp [Morph.StoreEval.hasRef, ih]
  | pipe a f _ _ iha ihf =>
      simp [Morph.StoreEval.hasRef, iha, ihf]
  | typeAsc e' τ _ ih =>
      simp [Morph.StoreEval.hasRef, ih]
  | match_ scrut arms hscrut hpat harms ihscrut iharms =>
      simp only [Morph.StoreEval.hasRef, ihscrut]
      exact hasRefBranches_false arms (fun p b hm => iharms p b hm)

end Morph.Frontend.HIRNoRef
