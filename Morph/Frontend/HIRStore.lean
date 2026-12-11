/- Copyright 2024-2025 The Morph Project Authors
SPDX-License-Identifier: Apache-2.0 -/

import Morph.Frontend.HIRInterp
import Morph.Frontend.HIRLower
import Morph.Frontend.HIREval
import Morph.StoreEval
import Morph.Proofs.Memory.Safety

/-!
# The store-aware HIR interpreter (ADR-043, the surface half)

`HIRInterp.evalHIR` is the HIR evaluator the `morph run --hir` pipeline
executes, and `HIRLower.toHIRAt` refuses the five ref forms: **HIR has no
ref constructors.** The store-aware evaluator therefore delegates:

* `SEnv` — the HIR environment plus the store it carries.
* `evalHIRStore` — the plain `evalHIR` with the store threaded beside it
  (one delegation arm); the frame lemma `evalHIRStore_frame` is `rfl`.
* `RefHIR`/`refHIROf` — the five ref forms' shapes, for the day
  `HIR.Expr` grows ref constructors: their arms then land in
  `evalHIRStore` before the delegation catch-all, and the frame keeps its
  scope by the same one-arm shape ADR-039's surface evaluator uses.

The earlier arm-mirrored design (one worker per `evalHIR` arm) was
replaced by this delegation: over a language with no store operations the
mirrored arms duplicated `evalHIR` exactly, and the frame lemma cost one
worker per arm. The delegation expresses the truth directly — over the
current HIR the store only travels.
-/

namespace Morph.Frontend.HIRInterpStore

open Morph (Memory Block)
open Morph.Core Morph.HIR
open HIREval

/-- The five ref forms as HIR arms: the surface constructors lowered by
their own HIR constructors, carrying the capability or type. -/
inductive RefHIR where
  | refCreate (e : HIR.Expr) (cap : Morph.Core.Capability) (τ : Morph.Core.Typ)
  | refLoad (e : HIR.Expr)
  | refStore (e v : HIR.Expr) (τ : Morph.Core.Typ)
  | refFree (e : HIR.Expr)
  | refCast (e : HIR.Expr) (cap : Morph.Core.Capability)
  deriving Repr

/-- The ref form a surface expression lowers to (`none` off the ref
forms): the five `toHIRAt` refusals, given a home. -/
def refHIROf : Morph.Syntax.Expr → Option RefHIR
  | .refCreate e cap τ =>
      (HIRLower.toHIRAt 0 e).map fun e' => .refCreate e' cap τ
  | .refLoad e => (HIRLower.toHIRAt 0 e).map fun e' => .refLoad e'
  | .refStore e v τ =>
      match HIRLower.toHIRAt 0 e, HIRLower.toHIRAt 0 v with
      | some e', some v' => some (.refStore e' v' τ)
      | _, _ => none
  | .refFree e => (HIRLower.toHIRAt 0 e).map fun e' => .refFree e'
  | .refCast e cap => (HIRLower.toHIRAt 0 e).map fun e' => .refCast e' cap
  | _ => none

/-- The store-threaded environment: the HIR environment plus the store
authority. -/
structure SEnv where
  henv : HIREval.HEnv
  store : Memory

instance : Inhabited SEnv where
  default := ⟨[], Memory.empty⟩

/-- The store-aware HIR evaluator. HIR has no ref constructors
(`HIRLower.toHIRAt` refuses all five), so over the current HIR language
the store threads unchanged: the evaluator **delegates** to `evalHIR`
with the store carried beside it. When `HIR.Expr` grows the five ref
constructors (the C1 syntax slice), their arms land here, before the
delegation catch-all — the frame lemma keeps its scope by the same
one-arm shape ADR-039's surface evaluator uses. -/
def evalHIRStore : Nat → SEnv → HIR.Expr → Option (HIR.Expr × SEnv)
  | 0, _, _ => none
  | fuel + 1, senv, e =>
      (evalHIR fuel senv.henv e).map fun v => (v, senv)

/-- **The frame lemma** (the HIR half of ADR-043's bridge): the store
interpreter is the plain evaluator with the store threaded unchanged.
Immediate by the delegation: HIR has no ref constructors, so there is
nothing for the store to do but travel. -/
theorem evalHIRStore_frame (fuel : Nat) (senv : SEnv) (e : HIR.Expr) :
    evalHIRStore (fuel + 1) senv e = (evalHIR fuel senv.henv e).map
      fun v => (v, senv) := rfl

/-- The zero-fuel case. -/
theorem evalHIRStore_zero (senv : SEnv) (e : HIR.Expr) :
    evalHIRStore 0 senv e = none := rfl

/-- The store never changes over the current HIR: every successful
evaluation returns the store it started with. -/
theorem evalHIRStore_store (fuel : Nat) (senv : SEnv) (e : HIR.Expr)
    (v : HIR.Expr) (s' : SEnv)
    (h : evalHIRStore (fuel + 1) senv e = some (v, s')) : s' = senv := by
  rw [evalHIRStore_frame] at h
  obtain ⟨w, hw, hpair⟩ := Option.map_eq_some_iff.mp h
  exact (Prod.mk.inj hpair).2.symm

/-- The value agreement: the store interpreter's value is the plain
evaluator's. -/
theorem evalHIRStore_value (fuel : Nat) (senv : SEnv) (e : HIR.Expr)
    (v : HIR.Expr) (s' : SEnv)
    (h : evalHIRStore (fuel + 1) senv e = some (v, s')) :
    evalHIR fuel senv.henv e = some v := by
  rw [evalHIRStore_frame] at h
  obtain ⟨w, hw, hpair⟩ := Option.map_eq_some_iff.mp h
  rw [(Prod.mk.inj hpair).1] at hw
  exact hw

end Morph.Frontend.HIRInterpStore
