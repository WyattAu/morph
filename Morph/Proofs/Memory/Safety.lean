/- Copyright 2024-2025 The Morph Project Authors
SPDX-License-Identifier: Apache-2.0 -/

import Morph.MemoryLemmas
import Morph.StoreEval

/-! # D1 preservation (S6)

`HeapSafe` is preserved by allocation and freeing unconditionally, and
by block writes under the allocated premise. Two honest deviations
from the `heapWrite_safe` sketch in `docs/STAGED-SCOPE.md` §4, both
forced by the tree rather than chosen:

- The sketched shape presumes partial wrappers (`= some h'`), but no
  partial memory ops exist — `Block.write`/`read` and `Memory.free`
  are total. The theorems below are the total-op version: `HeapSafe`
  in, `HeapSafe` out, with no `Option` in between.
- `Block.write` performs no state check (the S5/S6 pins exhibit the
  bypass: writing into a freed block and installing it by hand), so
  write-preservation carries the allocated premise. `Memory.free`
  needs no premise — scrub-in-`free` (S6 provisional, revertible)
  makes the freed clause hold by construction.
- Read-preservation is vacuous and so not stated: `Block.read` and
  `Memory.getBlock?` are pure projections; no memory-level read
  modifies state, so there is nothing to preserve.

Provisional status: the scrub-in-`free` default stands in for the S5
attack per the sprint's dated-decision rule; a wrong default here
costs a revert of `Block.freeBlock` plus the two `freeBlock_*` lemmas in
`Morph.MemoryLemmas`, nothing else.
-/

open Morph

namespace Morph.Proofs.Memory

/-- **A run keeps the store safe**: every `RefStmts` evaluation preserves
`HeapSafe` (the accessors are the only store authority, and each preserves
it; the cast only narrows rights). -/
theorem evalStore_heapSafe (fuel : Nat) :
    ∀ (m : Memory) (ctx : Morph.Executable.Context) (e : Morph.Syntax.Expr),
      Morph.StoreEval.RefStmts e → Memory.HeapSafe m →
        ∀ v m', Morph.StoreEval.evalStore fuel m ctx e = some (v, m') →
          Memory.HeapSafe m' := by
  induction fuel with
  | zero =>
      intro m ctx e hs hsafe v m' heval
      simp [Morph.StoreEval.evalStore] at heval
  | succ fuel ih =>
      intro m ctx e hs hsafe v m' heval
      cases hs with
      | bvar n =>
          cases hv : ctx.getBv? n with
          | none => simp [Morph.StoreEval.evalStore, hv] at heval
          | some val =>
              simp [Morph.StoreEval.evalStore, hv] at heval
              obtain ⟨-, rfl⟩ := heval
              exact hsafe
      | fvar name =>
          cases hv : ctx.getFv? name with
          | none => simp [Morph.StoreEval.evalStore, hv] at heval
          | some val =>
              simp [Morph.StoreEval.evalStore, hv] at heval
              obtain ⟨-, rfl⟩ := heval
              exact hsafe
      | lit val =>
          simp [Morph.StoreEval.evalStore] at heval
          obtain ⟨-, rfl⟩ := heval
          exact hsafe
      | lam n body =>
          simp [Morph.StoreEval.evalStore] at heval
          obtain ⟨-, rfl⟩ := heval
          exact hsafe
      | none_ =>
          simp [Morph.StoreEval.evalStore] at heval
          obtain ⟨-, rfl⟩ := heval
          exact hsafe
      | refCreate a cap t ha =>
          unfold Morph.StoreEval.evalStore at heval
          cases hsub : Morph.StoreEval.evalStore fuel m ctx a with
          | none => simp [hsub] at heval
          | some avm1 =>
              obtain ⟨av, m1⟩ := avm1
              obtain hsafe1 := ih m ctx a ha hsafe av m1 hsub
              cases av with
              | lit val =>
                  simp [hsub] at heval
                  obtain ⟨-, rfl⟩ := heval
                  exact allocate_preserves m1 (Morph.Memory.layoutOf t).1 1 hsafe1
              | _ => simp [hsub] at heval
      | refLoad a ha =>
          unfold Morph.StoreEval.evalStore at heval
          cases hsub : Morph.StoreEval.evalStore fuel m ctx a with
          | none => simp [hsub] at heval
          | some avm1 =>
              obtain ⟨av, m1⟩ := avm1
              obtain hsafe1 := ih m ctx a ha hsafe av m1 hsub
              cases av with
              | lit val =>
                  cases val with
                  | loc id =>
                      simp [hsub] at heval
                      split at heval
                      · obtain ⟨-, rfl⟩ := heval
                        exact hsafe1
                      · simp at heval
                  | _ => simp [hsub] at heval
              | _ => simp [hsub] at heval
      | refStore a v0 t ha hv0 =>
          unfold Morph.StoreEval.evalStore at heval
          cases hsub : Morph.StoreEval.evalStore fuel m ctx a with
          | none => simp [hsub] at heval
          | some avm1 =>
              obtain ⟨av, m1⟩ := avm1
              obtain hsafe1 := ih m ctx a ha hsafe av m1 hsub
              cases hsub2 : Morph.StoreEval.evalStore fuel m1 ctx v0 with
              | none => simp [hsub, hsub2] at heval
              | some vvm2 =>
                  obtain ⟨vv, m2⟩ := vvm2
                  obtain hsafe2 := ih m1 ctx v0 hv0 hsafe1 vv m2 hsub2
                  cases av with
                  | lit val =>
                      cases val with
                      | loc id =>
                          cases vv with
                          | lit val2 =>
                              simp [hsub, hsub2] at heval
                              obtain ⟨-, rfl⟩ := heval
                              exact writeByte_preserves m2 ⟨id⟩ 0 _ hsafe2
                          | _ => simp [hsub, hsub2] at heval
                      | _ => simp [hsub, hsub2] at heval
                  | _ => simp [hsub, hsub2] at heval
      | refFree a ha =>
          unfold Morph.StoreEval.evalStore at heval
          cases hsub : Morph.StoreEval.evalStore fuel m ctx a with
          | none => simp [hsub] at heval
          | some avm1 =>
              obtain ⟨av, m1⟩ := avm1
              obtain hsafe1 := ih m ctx a ha hsafe av m1 hsub
              cases av with
              | lit val =>
                  cases val with
                  | loc id =>
                      simp [hsub] at heval
                      obtain ⟨-, rfl⟩ := heval
                      exact free_preserves m1 ⟨id⟩ hsafe1
                  | _ => simp [hsub] at heval
              | _ => simp [hsub] at heval
      | refCast a cap ha =>
          obtain ⟨av, m1, hsub, hcast⟩ :=
            Morph.StoreEval.refCast_spec fuel m ctx a cap v m' heval
          have hsafe1 := ih m ctx a ha hsafe av m1 hsub
          exact castAt_heapSafe hsafe1 hcast

/-- **The multi-step safety invariant** (M12): a whole sequence of
fragment expressions keeps `HeapSafe` — the single-step theorem lifted over
the store-threaded list. -/
theorem evalStoreSeq_heapSafe (fuel : Nat) :
    ∀ (m : Memory) (ctx : Morph.Executable.Context) (es : List Morph.Syntax.Expr),
      (∀ e ∈ es, Morph.StoreEval.RefStmts e) → Memory.HeapSafe m →
        ∀ vs m', Morph.StoreEval.evalStoreSeq fuel m ctx es = some (vs, m') →
          Memory.HeapSafe m' := by
  induction fuel with
  | zero =>
      intro m ctx es _ hsafe vs m' h
      cases es with
      | nil =>
          simp [Morph.StoreEval.evalStoreSeq] at h
          obtain ⟨rfl, rfl⟩ := h
          exact hsafe
      | cons e es => simp [Morph.StoreEval.evalStoreSeq] at h
  | succ fuel ih =>
      intro m ctx es hs hsafe vs m' h
      cases es with
      | nil =>
          simp [Morph.StoreEval.evalStoreSeq] at h
          obtain ⟨rfl, rfl⟩ := h
          exact hsafe
      | cons e es =>
          simp only [Morph.StoreEval.evalStoreSeq] at h
          obtain ⟨⟨v, m1⟩, h1, h2⟩ := Morph.StoreEval.bind_some_spec h
          obtain ⟨⟨vs', m2⟩, h2', h3⟩ := Morph.StoreEval.bind_some_spec h2
          simp only [Option.some.injEq] at h3
          have hm2 : m2 = m' := (Prod.mk.inj h3).2
          subst hm2
          have hs1 := evalStore_heapSafe fuel m ctx e
            (hs e (List.mem_cons_self ..)) hsafe v m1 h1
          exact ih m1 ctx es
            (fun e' he' => hs e' (List.mem_cons_of_mem _ he')) hs1 vs' m2 h2'

end Morph.Proofs.Memory

