/- Copyright 2024-2025 The Morph Project Authors
SPDX-License-Identifier: Apache-2.0 -/

import Morph.MIR
import Morph.StoreEval
import Morph.Proofs.Memory.Safety

/-!
# The store-threaded MIR step (ADR-043's model level)

`MIR.evalInstr` is the pure step: the memory instructions are `none`
stubs until a store is in scope. This module puts the store authority in
scope beside it:

* `layoutOf` - the word layout of a type (size, alignment): the one
  function ADR-043 shares between the model and the driver. The first
  slice is deliberately coarse (one machine word for the handle types,
  one byte for `bool`, nothing for unit); the typed cell refines it.
* `evalInstrStore` - the store-threaded step over `Memory` (the
  authority, ADR-037): allocation mints at the cursor, load/store go
  through the checked accessors, free scrubs. Off the memory instructions
  it is `MIR.evalInstr` with the store threaded unchanged
  (`evalInstrStore_pure`).
* The store invariant over it: `evalInstrStore_heapSafe` (a step keeps
  `HeapSafe`).
-/

namespace Morph.MIRStore

open Morph Morph.MIR

/-- The word layout of a type: (size, alignment) in bytes. The first
slice: one machine word for the handle types, one byte for `bool`,
nothing for unit, and a word for everything else. The typed cell refines
this per type. -/
def layoutOf : Morph.Core.Typ → Nat × Nat
  | .boolType => (1, 1)
  | .unitType => (0, 1)
  | _ => (8, 8)

/-- The instructions whose step touches the store. -/
def touchesStore : MIR.Instr → Bool
  | .load _ _ _ => true
  | .store _ _ _ => true
  | .alloc _ _ _ => true
  | .free _ => true
  | .cast _ _ _ => true
  | _ => false

/-- The store-threaded MIR step over the memory authority. The memory
instructions are the authority's accessors; every other instruction is
the pure step with the store threaded. -/
def evalInstrStore (m : Memory) (env : MIR.Env) :
    MIR.Instr → Option (MIR.Env × Memory)
  | .alloc dst _cap τ =>
      let p := m.allocate (layoutOf τ).1 (layoutOf τ).2
      some (env.update dst (.loc p.2.id), p.1)
  | .load dst loc _cap =>
      match env loc with
      | some (.loc id) =>
          match m.readByte ⟨id⟩ 0 with
          | some b => some (env.update dst (.int (b.toUInt8.toNat : Int)), m)
          | none => none
      | _ => none
  | .store loc src _cap =>
      match env loc, env src with
      | some (.loc id), some v =>
          some (env, m.writeByte ⟨id⟩ 0 (Morph.StoreEval.valueToByte v))
      | _, _ => none
  | .free loc =>
      match env loc with
      | some (.loc id) => some (env, m.free ⟨id⟩)
      | _ => none
  -- ADR-042's attenuation: narrow the block's rights to exactly `cap`
  -- (the authority's `castAt`), the capability's code as the status. A
  -- refusal (no block, or the block lacks the right) is `none` — stuck,
  -- like every other refused step.
  | .cast dst loc cap =>
      match env loc with
      | some (.loc id) =>
          match Morph.StoreEval.castAt (.lit (.loc id)) m cap with
          | some (_, m') => some (env.update dst (.int (capCode cap)), m')
          | none => none
      | _ => none
  | i => (MIR.evalInstr env i).map fun env' => (env', m)

/-- Off the memory instructions the store step is the pure step with the
store threaded unchanged: every theorem about `evalInstr` keeps its
scope. -/
theorem evalInstrStore_pure {m : Memory} {env : MIR.Env} {i : MIR.Instr}
    (h : touchesStore i = false) :
    evalInstrStore m env i = (MIR.evalInstr env i).map (fun env' => (env', m)) := by
  cases i <;> simp [touchesStore, evalInstrStore] at h ⊢

/-- A store step keeps the store safe: allocation, the checked write, and
freeing preserve `HeapSafe`, and the other arms leave the store alone
(the pure bridge). -/
theorem evalInstrStore_heapSafe (m : Memory) (env : MIR.Env) (i : MIR.Instr)
    (hsafe : Memory.HeapSafe m) :
    ∀ env' m', evalInstrStore m env i = some (env', m') → Memory.HeapSafe m' := by
  by_cases h : touchesStore i = false
  · intro env' m' he
    rw [evalInstrStore_pure h] at he
    obtain ⟨env0, _, hpair⟩ := Option.map_eq_some_iff.mp he
    obtain ⟨rfl, rfl⟩ := hpair
    exact hsafe
  · cases i with
    | load dst loc cap =>
      intro env' m' he
      simp only [evalInstrStore] at he
      split at he
      · split at he
        · simp only [Option.some.injEq, Prod.mk.injEq] at he
          obtain ⟨-, rfl⟩ := he
          exact hsafe
        · cases he
      · cases he
    | store loc src cap =>
      intro env' m' he
      simp only [evalInstrStore] at he
      split at he
      · simp only [Option.some.injEq, Prod.mk.injEq] at he
        obtain ⟨rfl, rfl⟩ := he
        exact Morph.Proofs.Memory.writeByte_preserves m _ _ _ hsafe
      · cases he
    | alloc dst cap τ =>
      intro env' m' he
      simp only [evalInstrStore] at he
      simp only [Option.some.injEq, Prod.mk.injEq] at he
      obtain ⟨-, rfl⟩ := he
      exact Morph.Proofs.Memory.allocate_preserves m _ _ hsafe
    | free loc =>
      intro env' m' he
      simp only [evalInstrStore] at he
      split at he
      · simp only [Option.some.injEq, Prod.mk.injEq] at he
        obtain ⟨rfl, rfl⟩ := he
        exact Morph.Proofs.Memory.free_preserves m _ hsafe
      · cases he
    | cast dst loc cap =>
      intro env' m' he
      simp only [evalInstrStore] at he
      split at he
      · split at he
        · rename_i hloc hcast
          simp only [Option.some.injEq, Prod.mk.injEq] at he
          obtain ⟨-, rfl⟩ := he
          exact Morph.Proofs.Memory.castAt_heapSafe hsafe hcast
        · cases he
      · cases he
    | const dst v => simp [touchesStore] at h
    | copy dst src => simp [touchesStore] at h
    | unop dst op src τ => simp [touchesStore] at h
    | binop dst op l r τ => simp [touchesStore] at h
    | call dst fn args => simp [touchesStore] at h
    | phi dst pred src => simp [touchesStore] at h
    | allocClosure dst fn captures => simp [touchesStore] at h
    | callClosure dst clo args => simp [touchesStore] at h

/-- A store step keeps the cursor invariant and only attenuates rights:
allocation mints above the cursor, the checked write and free keep the ids,
and the other arms leave the store alone. -/
theorem evalInstrStore_rights (m : Memory) (env : MIR.Env) (i : MIR.Instr)
    (hfresh : Morph.StoreEval.IdsFresh m) :
    ∀ env' m', evalInstrStore m env i = some (env', m') →
      Morph.StoreEval.IdsFresh m' ∧ Morph.StoreEval.RightsMono m m' := by
  by_cases h : touchesStore i = false
  · intro env' m' he
    rw [evalInstrStore_pure h] at he
    obtain ⟨env0, _, hpair⟩ := Option.map_eq_some_iff.mp he
    obtain ⟨rfl, rfl⟩ := hpair
    exact ⟨hfresh, Morph.StoreEval.RightsMono.refl m⟩
  · cases i with
    | load dst loc cap =>
      intro env' m' he
      simp only [evalInstrStore] at he
      split at he
      · split at he
        · simp only [Option.some.injEq, Prod.mk.injEq] at he
          obtain ⟨-, rfl⟩ := he
          exact ⟨hfresh, Morph.StoreEval.RightsMono.refl m⟩
        · cases he
      · cases he
    | store loc src cap =>
      intro env' m' he
      simp only [evalInstrStore] at he
      split at he
      · simp only [Option.some.injEq, Prod.mk.injEq] at he
        obtain ⟨rfl, rfl⟩ := he
        exact ⟨Morph.StoreEval.IdsFresh_writeByte m _ _ _ hfresh,
          Morph.StoreEval.RightsMono.writeByte m _ _ _⟩
      · cases he
    | alloc dst cap τ =>
      intro env' m' he
      simp only [evalInstrStore] at he
      simp only [Option.some.injEq, Prod.mk.injEq] at he
      obtain ⟨-, rfl⟩ := he
      exact ⟨Morph.StoreEval.IdsFresh_allocate m _ _ hfresh,
        Morph.StoreEval.RightsMono.allocate m _ _ hfresh⟩
    | free loc =>
      intro env' m' he
      simp only [evalInstrStore] at he
      split at he
      · simp only [Option.some.injEq, Prod.mk.injEq] at he
        obtain ⟨rfl, rfl⟩ := he
        exact ⟨Morph.StoreEval.IdsFresh_free m _ hfresh,
          Morph.StoreEval.RightsMono.free m _⟩
      · cases he
    | cast dst loc cap =>
      intro env' m' he
      simp only [evalInstrStore] at he
      split at he
      · split at he
        · rename_i hloc hcast
          simp only [Option.some.injEq, Prod.mk.injEq] at he
          obtain ⟨-, rfl⟩ := he
          exact ⟨Morph.StoreEval.IdsFresh_castAt hcast hfresh,
            Morph.StoreEval.castAt_rights hcast⟩
        · cases he
      · cases he
    | const dst v => simp [touchesStore] at h
    | copy dst src => simp [touchesStore] at h
    | unop dst op src τ => simp [touchesStore] at h
    | binop dst op l r τ => simp [touchesStore] at h
    | call dst fn args => simp [touchesStore] at h
    | phi dst pred src => simp [touchesStore] at h
    | allocClosure dst fn captures => simp [touchesStore] at h
    | callClosure dst clo args => simp [touchesStore] at h

end Morph.MIRStore
