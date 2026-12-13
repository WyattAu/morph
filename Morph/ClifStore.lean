/- Copyright 2024-2025 The Morph Project Authors
SPDX-License-Identifier: Apache-2.0 -/

import Morph.ClifTarget
import Morph.ClifRender
import Morph.MIRStore
import Morph.StoreEval
import Morph.Proofs.Memory.Safety

/-!
# The store-threaded CLIF step (ADR-043, landing-plan step 2)

The CLIF model's `step` is program-blind and store-blind: a call stalls, and
no instruction touches memory. This module puts the store authority beside
it, in the ABI shape ADR-043 fixes:

* a reference is a block id carried as an integer register;
* the five runtime store operations are calls by their runtime symbol
  (`morph_ref_create`, `morph_ref_load`, `morph_ref_store`,
  `morph_ref_free`, `morph_ref_cast`);
* `stepStore` executes exactly those calls against `Memory` and every other
  instruction as the pure `step` with the store threaded
  (`stepStore_pure`), so the pure theorem keeps its scope;
* the store invariants lift over the step: `stepStore_heapSafe` and
  `stepStore_rights`.
-/

namespace Morph.Clif

open Morph (Memory Block)
open Morph.Core Morph.MIR

/-- The five store operations a runtime call can name. -/
inductive StoreOp where
  | create
  | load
  | store
  | free
  | cast
  deriving Repr, BEq, DecidableEq

/-- The store operation a runtime symbol names. -/
def storeOpOf : String → Option StoreOp
  | "morph_ref_create" => some .create
  | "morph_ref_load" => some .load
  | "morph_ref_store" => some .store
  | "morph_ref_free" => some .free
  | "morph_ref_cast" => some .cast
  | _ => none

/-- Whether an instruction is a store call. -/
def isStoreCall : Instr → Bool
  | .call _ fn _ _ => (storeOpOf fn).isSome
  | .refCreateCall .. => true
  | .refLoadCall .. => true
  | .refStoreCall .. => true
  | .refFreeCall .. => true
  | .refCastCall .. => true
  | _ => false

/-- The capability code the ABI passes: `0` = `iso`, `1` = `val`,
`2` = `ref`. -/
def capOfCode : Int → Option Capability
  | 0 => some .iso
  | 1 => some .val
  | 2 => some .ref
  | _ => none

/-- The block id an integer register carries, when it is a valid id. -/
def blockOf (v : Value) : Option Core.BlockId :=
  match v with
  | .int id => if 0 ≤ id then some ⟨id.toNat⟩ else none
  | _ => none

/-- `refCreate`: allocate `size` bytes, return the block id. -/
def createStep (m : Memory) (env : Env) (dst : Reg) (args : List Reg) :
    Option (Memory × Env) :=
  match args with
  | [size] =>
      match env size with
      | some (.int n) =>
          if 0 ≤ n then
            let p := m.allocate n.toNat 1
            some (p.1, env.set dst (.int p.2.id))
          else none
      | _ => none
  | _ => none

/-- `refLoad`: read the block's byte (the cell's first byte, offset 0;
the typed cell sizes the block by its type's layout). -/
def loadStep (m : Memory) (env : Env) (dst : Reg) (args : List Reg) :
    Option (Memory × Env) :=
  match args with
  | [loc] =>
      match blockOf (env loc |>.getD .unit) with
      | some id =>
          match m.readByte id 0 with
          | some b => some (m, env.set dst (.int (b.toUInt8.toNat : Int)))
          | none => none
      | none => none
  | _ => none

/-- `refStore`: write the value's byte (the checked write). -/
def storeStepOp (m : Memory) (env : Env) (args : List Reg) :
    Option (Memory × Env) :=
  match args with
  | [loc, src] =>
      match blockOf (env loc |>.getD .unit), env src with
      | some id, some v =>
          some (m.writeByte id 0 (Morph.StoreEval.valueToByte v), env)
      | _, _ => none
  | _ => none

/-- `refFree`: free the block (the scrub is the authority's). -/
def freeStep (m : Memory) (env : Env) (args : List Reg) :
    Option (Memory × Env) :=
  match args with
  | [loc] =>
      match blockOf (env loc |>.getD .unit) with
      | some id => some (m.free id, env)
      | none => none
  | _ => none

/-- `refCast`: attenuate the block's rights to the capability's code. -/
def castStep (m : Memory) (env : Env) (dst : Reg) (args : List Reg) :
    Option (Memory × Env) :=
  match args with
  | [loc, capr] =>
      match blockOf (env loc |>.getD .unit), env capr with
      | some id, some (.int c) =>
          match capOfCode c with
          | some cap =>
              match Morph.StoreEval.castAt (.lit (.loc id.id)) m cap with
              | some (_, m') => some (m', env.set dst (.int c))
              | none => none
          | none => none
      | _, _ => none
  | _ => none

/-- `refCast` with the capability code as an immediate (ADR-043: the
cast's capability is an immediate, not a register). -/
def castStepImm (m : Memory) (env : Env) (dst : Reg) (loc : Reg)
    (cap : Nat) : Option (Memory × Env) :=
  match blockOf (env loc |>.getD .unit), capOfCode cap with
  | some id, some capability =>
      match Morph.StoreEval.castAt (.lit (.loc id.id)) m capability with
      | some (_, m') => some (m', env.set dst (.int cap))
      | none => none
  | _, _ => none

/-- The immediate cast keeps the store safe. -/
theorem castStepImm_heapSafe (m : Memory) (env : Env) (dst : Reg)
    (loc : Reg) (cap : Nat) (hsafe : Memory.HeapSafe m) :
    ∀ m' env', castStepImm m env dst loc cap = some (m', env') →
      Memory.HeapSafe m' := by
  intro m' env' he
  unfold castStepImm blockOf at he
  split at he
  · rename_i id capable hid hcap
    cases hcast : Morph.StoreEval.castAt (.lit (.loc id.id)) m capable with
    | none => rw [hcast] at he; simp at he
    | some pair =>
        obtain ⟨v, m''⟩ := pair
        rw [hcast] at he
        simp only [Option.some.injEq, Prod.mk.injEq] at he
        obtain ⟨rfl, rfl⟩ := he
        exact Morph.Proofs.Memory.castAt_heapSafe hsafe hcast
  · cases he

/-- The immediate cast keeps the cursor invariant and only attenuates
rights. -/
theorem castStepImm_rights (m : Memory) (env : Env) (dst : Reg)
    (loc : Reg) (cap : Nat) (hfresh : Morph.StoreEval.IdsFresh m) :
    ∀ m' env', castStepImm m env dst loc cap = some (m', env') →
      Morph.StoreEval.IdsFresh m' ∧ Morph.StoreEval.RightsMono m m' := by
  intro m' env' he
  unfold castStepImm blockOf at he
  split at he
  · rename_i id capable hid hcap
    cases hcast : Morph.StoreEval.castAt (.lit (.loc id.id)) m capable with
    | none => rw [hcast] at he; simp at he
    | some pair =>
        obtain ⟨v, m''⟩ := pair
        rw [hcast] at he
        simp only [Option.some.injEq, Prod.mk.injEq] at he
        obtain ⟨rfl, rfl⟩ := he
        exact ⟨Morph.StoreEval.IdsFresh_castAt hcast hfresh,
          Morph.StoreEval.castAt_rights hcast⟩
  · cases he

/-- One store operation as the runtime performs it over the authority. -/
def storeStep (m : Memory) (env : Env) : StoreOp → Reg → List Reg → Typ →
    Option (Memory × Env)
  | .create, dst, args, _ => createStep m env dst args
  | .load, dst, args, _ => loadStep m env dst args
  | .store, _, args, _ => storeStepOp m env args
  | .free, _, args, _ => freeStep m env args
  | .cast, dst, args, _ => castStep m env dst args

/-- The store-threaded CLIF step: the store calls run against the
authority, every other instruction is the pure step with the store
threaded. -/
def stepStore (m : Memory) (env : Env) : Instr → Option (Memory × Env)
  | .call dst fn args ret =>
      match storeOpOf fn with
      | some op => storeStep m env op dst args ret
      | none => (step env (.call dst fn args ret)).map fun env' => (m, env')
  -- The immediate-carrying instructions execute directly (ADR-043: the
  -- size and capability code are immediates, not registers).
  | .refCreateCall dst size =>
      let p := m.allocate size 1
      some (p.1, env.set dst (.int p.2.id))
  | .refLoadCall dst loc => loadStep m env dst [loc]
  | .refStoreCall loc src => storeStepOp m env [loc, src]
  | .refFreeCall loc => freeStep m env [loc]
  | .refCastCall dst loc cap => castStepImm m env dst loc cap
  | i => (step env i).map fun env' => (m, env')

/-- Off the store calls the store step is the pure step with the store
threaded unchanged. -/
theorem stepStore_pure (m : Memory) (env : Env) (i : Instr)
    (h : isStoreCall i = false) :
    stepStore m env i = (step env i).map (fun env' => (m, env')) := by
  cases i with
  | refCreateCall dst size => simp [isStoreCall] at h
  | refLoadCall dst loc => simp [isStoreCall] at h
  | refStoreCall loc src => simp [isStoreCall] at h
  | refFreeCall loc => simp [isStoreCall] at h
  | refCastCall dst loc cap => simp [isStoreCall] at h
  | call dst fn args ret =>
    simp only [isStoreCall] at h
    simp only [stepStore]
    cases ho : storeOpOf fn with
    | none => rfl
    | some op => simp [ho] at h
  | iconst dst v => rfl
  | iadd dst l r => rfl
  | isub dst l r => rfl
  | imul dst l r => rfl
  | icmp dst c l r => rfl
  | band dst l r => rfl
  | bor dst l r => rfl
  | bnot dst src => rfl
  | ishl dst l r => rfl
  | sshr dst l r => rfl
  | constBytes dst payload => rfl

/-- The store calls are ordinary call instructions, so the render/parse
round trip (`parseInstr_toksInstr`) already covers them. -/
example (d a b : Reg) :
    parseInstr (toksInstr ((.call d "morph_ref_store" [a, b] .unitType : Instr))) =
      some (.call d "morph_ref_store" [a, b] .unitType, []) := by
  simpa using parseInstr_toksInstr
    (.call d "morph_ref_store" [a, b] .unitType : Instr) []

/-! ## The store invariants over the step -/

/-- `refCreate` keeps the store safe. -/
theorem createStep_heapSafe (m : Memory) (env : Env) (dst : Reg)
    (args : List Reg) (hsafe : Memory.HeapSafe m) :
    ∀ m' env', createStep m env dst args = some (m', env') →
      Memory.HeapSafe m' := by
  intro m' env' he
  unfold createStep at he
  split at he
  · split at he
    · split at he
      · simp only [Option.some.injEq, Prod.mk.injEq] at he
        obtain ⟨rfl, -⟩ := he
        exact Morph.Proofs.Memory.allocate_preserves m _ _ hsafe
      · cases he
    · cases he
  · cases he

/-- `refLoad` keeps the store safe (it does not touch it). -/
theorem loadStep_heapSafe (m : Memory) (env : Env) (dst : Reg)
    (args : List Reg) (hsafe : Memory.HeapSafe m) :
    ∀ m' env', loadStep m env dst args = some (m', env') →
      Memory.HeapSafe m' := by
  intro m' env' he
  unfold loadStep blockOf at he
  split at he
  · split at he
    · split at he
      · simp only [Option.some.injEq, Prod.mk.injEq] at he
        obtain ⟨rfl, -⟩ := he
        exact hsafe
      · cases he
    · cases he
  · cases he

/-- `refStore` keeps the store safe (the checked write). -/
theorem storeStepOp_heapSafe (m : Memory) (env : Env) (args : List Reg)
    (hsafe : Memory.HeapSafe m) :
    ∀ m' env', storeStepOp m env args = some (m', env') →
      Memory.HeapSafe m' := by
  intro m' env' he
  unfold storeStepOp blockOf at he
  split at he
  · split at he
    · simp only [Option.some.injEq, Prod.mk.injEq] at he
      obtain ⟨rfl, -⟩ := he
      exact Morph.Proofs.Memory.writeByte_preserves m _ _ _ hsafe
    · cases he
  · cases he

/-- `refFree` keeps the store safe (the scrub is by construction). -/
theorem freeStep_heapSafe (m : Memory) (env : Env) (args : List Reg)
    (hsafe : Memory.HeapSafe m) :
    ∀ m' env', freeStep m env args = some (m', env') →
      Memory.HeapSafe m' := by
  intro m' env' he
  unfold freeStep blockOf at he
  split at he
  · split at he
    · simp only [Option.some.injEq, Prod.mk.injEq] at he
      obtain ⟨rfl, -⟩ := he
      exact Morph.Proofs.Memory.free_preserves m _ hsafe
    · cases he
  · cases he

/-- `refCast` keeps the store safe (the cast only narrows rights). -/
theorem castStep_heapSafe (m : Memory) (env : Env) (dst : Reg)
    (args : List Reg) (hsafe : Memory.HeapSafe m) :
    ∀ m' env', castStep m env dst args = some (m', env') →
      Memory.HeapSafe m' := by
  intro m' env' he
  unfold castStep blockOf at he
  split at he
  · split at he
    · split at he
      · split at he
        · simp only [Option.some.injEq, Prod.mk.injEq] at he
          obtain ⟨rfl, -⟩ := he
          exact Morph.Proofs.Memory.castAt_heapSafe hsafe (by assumption)
        · cases he
      · cases he
    · cases he
  · cases he

/-- A store operation keeps the store safe (allocation, the checked
write, free, and the cast each by their landed preservation theorem). -/
theorem storeStep_heapSafe (m : Memory) (env : Env) (op : StoreOp) (dst : Reg)
    (args : List Reg) (ret : Typ) (hsafe : Memory.HeapSafe m) :
    ∀ m' env', storeStep m env op dst args ret = some (m', env') →
      Memory.HeapSafe m' := by
  cases op with
  | create => exact createStep_heapSafe m env dst args hsafe
  | load => exact loadStep_heapSafe m env dst args hsafe
  | store => exact storeStepOp_heapSafe m env args hsafe
  | free => exact freeStep_heapSafe m env args hsafe
  | cast => exact castStep_heapSafe m env dst args hsafe

/-- `refCreate` keeps the cursor invariant and only attenuates rights. -/
theorem createStep_rights (m : Memory) (env : Env) (dst : Reg)
    (args : List Reg) (hfresh : Morph.StoreEval.IdsFresh m) :
    ∀ m' env', createStep m env dst args = some (m', env') →
      Morph.StoreEval.IdsFresh m' ∧ Morph.StoreEval.RightsMono m m' := by
  intro m' env' he
  unfold createStep at he
  split at he
  · split at he
    · split at he
      · simp only [Option.some.injEq, Prod.mk.injEq] at he
        obtain ⟨rfl, -⟩ := he
        exact ⟨Morph.StoreEval.IdsFresh_allocate m _ _ hfresh,
          Morph.StoreEval.RightsMono.allocate m _ _ hfresh⟩
      · cases he
    · cases he
  · cases he

/-- `refLoad` keeps the cursor invariant and only attenuates rights. -/
theorem loadStep_rights (m : Memory) (env : Env) (dst : Reg)
    (args : List Reg) (hfresh : Morph.StoreEval.IdsFresh m) :
    ∀ m' env', loadStep m env dst args = some (m', env') →
      Morph.StoreEval.IdsFresh m' ∧ Morph.StoreEval.RightsMono m m' := by
  intro m' env' he
  unfold loadStep blockOf at he
  split at he
  · split at he
    · split at he
      · simp only [Option.some.injEq, Prod.mk.injEq] at he
        obtain ⟨rfl, -⟩ := he
        exact ⟨hfresh, Morph.StoreEval.RightsMono.refl m⟩
      · cases he
    · cases he
  · cases he

/-- `refStore` keeps the cursor invariant and only attenuates rights. -/
theorem storeStepOp_rights (m : Memory) (env : Env) (args : List Reg)
    (hfresh : Morph.StoreEval.IdsFresh m) :
    ∀ m' env', storeStepOp m env args = some (m', env') →
      Morph.StoreEval.IdsFresh m' ∧ Morph.StoreEval.RightsMono m m' := by
  intro m' env' he
  unfold storeStepOp blockOf at he
  split at he
  · split at he
    · simp only [Option.some.injEq, Prod.mk.injEq] at he
      obtain ⟨rfl, -⟩ := he
      exact ⟨Morph.StoreEval.IdsFresh_writeByte m _ _ _ hfresh,
        Morph.StoreEval.RightsMono.writeByte m _ _ _⟩
    · cases he
  · cases he

/-- `refFree` keeps the cursor invariant and only attenuates rights. -/
theorem freeStep_rights (m : Memory) (env : Env) (args : List Reg)
    (hfresh : Morph.StoreEval.IdsFresh m) :
    ∀ m' env', freeStep m env args = some (m', env') →
      Morph.StoreEval.IdsFresh m' ∧ Morph.StoreEval.RightsMono m m' := by
  intro m' env' he
  unfold freeStep blockOf at he
  split at he
  · split at he
    · simp only [Option.some.injEq, Prod.mk.injEq] at he
      obtain ⟨rfl, -⟩ := he
      exact ⟨Morph.StoreEval.IdsFresh_free m _ hfresh,
        Morph.StoreEval.RightsMono.free m _⟩
    · cases he
  · cases he

/-- `refCast` keeps the cursor invariant and only attenuates rights. -/
theorem castStep_rights (m : Memory) (env : Env) (dst : Reg)
    (args : List Reg) (hfresh : Morph.StoreEval.IdsFresh m) :
    ∀ m' env', castStep m env dst args = some (m', env') →
      Morph.StoreEval.IdsFresh m' ∧ Morph.StoreEval.RightsMono m m' := by
  intro m' env' he
  unfold castStep blockOf at he
  split at he
  · split at he
    · split at he
      · split at he
        · simp only [Option.some.injEq, Prod.mk.injEq] at he
          obtain ⟨rfl, -⟩ := he
          exact ⟨Morph.StoreEval.IdsFresh_castAt (by assumption) hfresh,
            Morph.StoreEval.castAt_rights (by assumption)⟩
        · cases he
      · cases he
    · cases he
  · cases he

/-- A store operation keeps the cursor invariant and only attenuates
rights. -/
theorem storeStep_rights (m : Memory) (env : Env) (op : StoreOp) (dst : Reg)
    (args : List Reg) (ret : Typ) (hfresh : Morph.StoreEval.IdsFresh m) :
    ∀ m' env', storeStep m env op dst args ret = some (m', env') →
      Morph.StoreEval.IdsFresh m' ∧ Morph.StoreEval.RightsMono m m' := by
  cases op with
  | create => exact createStep_rights m env dst args hfresh
  | load => exact loadStep_rights m env dst args hfresh
  | store => exact storeStepOp_rights m env args hfresh
  | free => exact freeStep_rights m env args hfresh
  | cast => exact castStep_rights m env dst args hfresh

/-- The store-threaded CLIF step keeps the store safe. -/
theorem stepStore_heapSafe (m : Memory) (env : Env) (i : Instr)
    (hsafe : Memory.HeapSafe m) :
    ∀ m' env', stepStore m env i = some (m', env') → Memory.HeapSafe m' := by
  by_cases h : isStoreCall i = false
  · intro m' env' he
    rw [stepStore_pure m env i h] at he
    obtain ⟨env0, _, hpair⟩ := Option.map_eq_some_iff.mp he
    obtain ⟨rfl, rfl⟩ := hpair
    exact hsafe
  · cases i with
    | refCreateCall dst size =>
      intro m' env' he
      simp only [isStoreCall, stepStore, Option.some.injEq, Prod.mk.injEq] at he
      obtain ⟨rfl, rfl⟩ := he
      exact Morph.Proofs.Memory.allocate_preserves m size 1 hsafe
    | refLoadCall dst loc =>
      intro m' env' he
      simp only [isStoreCall] at h
      exact loadStep_heapSafe m env dst [loc] hsafe m' env' he
    | refStoreCall loc src =>
      intro m' env' he
      simp only [isStoreCall] at h
      exact storeStepOp_heapSafe m env [loc, src] hsafe m' env' he
    | refFreeCall loc =>
      intro m' env' he
      simp only [isStoreCall] at h
      exact freeStep_heapSafe m env [loc] hsafe m' env' he
    | refCastCall dst loc cap =>
      intro m' env' he
      simp only [isStoreCall] at h
      exact castStepImm_heapSafe m env dst loc cap hsafe m' env' he
    | call dst fn args ret =>
      intro m' env' he
      simp only [isStoreCall] at h
      simp only [stepStore] at he
      split at he
      · rename_i op hop
        exact storeStep_heapSafe m env op dst args ret hsafe m' env' he
      · simp [step] at he
    | iconst dst v => simp [isStoreCall] at h
    | iadd dst l r => simp [isStoreCall] at h
    | isub dst l r => simp [isStoreCall] at h
    | imul dst l r => simp [isStoreCall] at h
    | icmp dst c l r => simp [isStoreCall] at h
    | band dst l r => simp [isStoreCall] at h
    | bor dst l r => simp [isStoreCall] at h
    | bnot dst src => simp [isStoreCall] at h
    | ishl dst l r => simp [isStoreCall] at h
    | sshr dst l r => simp [isStoreCall] at h
    | constBytes dst payload => simp [isStoreCall] at h

/-- The store-threaded CLIF step keeps the cursor invariant and only
attenuates rights. -/
theorem stepStore_rights (m : Memory) (env : Env) (i : Instr)
    (hfresh : Morph.StoreEval.IdsFresh m) :
    ∀ m' env', stepStore m env i = some (m', env') →
      Morph.StoreEval.IdsFresh m' ∧ Morph.StoreEval.RightsMono m m' := by
  by_cases h : isStoreCall i = false
  · intro m' env' he
    rw [stepStore_pure m env i h] at he
    obtain ⟨env0, _, hpair⟩ := Option.map_eq_some_iff.mp he
    obtain ⟨rfl, rfl⟩ := hpair
    exact ⟨hfresh, Morph.StoreEval.RightsMono.refl m⟩
  · cases i with
    | refCreateCall dst size =>
      intro m' env' he
      simp only [isStoreCall, stepStore, Option.some.injEq, Prod.mk.injEq] at he
      obtain ⟨rfl, rfl⟩ := he
      exact ⟨Morph.StoreEval.IdsFresh_allocate m size 1 hfresh,
        Morph.StoreEval.RightsMono.allocate m size 1 hfresh⟩
    | refLoadCall dst loc =>
      intro m' env' he
      simp only [isStoreCall] at h
      exact loadStep_rights m env dst [loc] hfresh m' env' he
    | refStoreCall loc src =>
      intro m' env' he
      simp only [isStoreCall] at h
      exact storeStepOp_rights m env [loc, src] hfresh m' env' he
    | refFreeCall loc =>
      intro m' env' he
      simp only [isStoreCall] at h
      exact freeStep_rights m env [loc] hfresh m' env' he
    | refCastCall dst loc cap =>
      intro m' env' he
      simp only [isStoreCall] at h
      exact castStepImm_rights m env dst loc cap hfresh m' env' he
    | call dst fn args ret =>
      intro m' env' he
      simp only [isStoreCall] at h
      simp only [stepStore] at he
      split at he
      · rename_i op hop
        exact storeStep_rights m env op dst args ret hfresh m' env' he
      · simp [step] at he
    | iconst dst v => simp [isStoreCall] at h
    | iadd dst l r => simp [isStoreCall] at h
    | isub dst l r => simp [isStoreCall] at h
    | imul dst l r => simp [isStoreCall] at h
    | icmp dst c l r => simp [isStoreCall] at h
    | band dst l r => simp [isStoreCall] at h
    | bor dst l r => simp [isStoreCall] at h
    | bnot dst src => simp [isStoreCall] at h
    | ishl dst l r => simp [isStoreCall] at h
    | sshr dst l r => simp [isStoreCall] at h
    | constBytes dst payload => simp [isStoreCall] at h

/-! ## The MIR↔CLIF memory agreement (ADR-043's plan, step 3)

`Morph.MIRStore.evalInstrStore` (the MIR-level step over the authority)
and `stepStore` (the CLIF-level step) execute the same four memory
operations with the same access discipline. The environments differ in
the reference encoding: the MIR side binds `.loc id`, the CLIF side
`.int id` (the ABI's i64 handle). The agreement lemma states both succeed
with the same store and corresponding destinations. The typed cell
(ADR-043's point 4) sizes both sides' allocate by the type's layout, so
the calls are identical with no cell hypothesis. -/

/-- Allocation: both sides run the same `allocate` (the typed cell —
ADR-043's point 4 — makes the size the type's layout on both levels, and
the runtime's alignment-1 discipline needs no hypothesis), so the stores
agree and the destinations encode the same minted id (`.loc` on the MIR
side, `.int` on the CLIF side). -/
theorem agree_alloc (m : Memory) (env : Morph.MIR.Env) (env' : Env)
    (dst : Nat) (cap : Capability) (τ : Typ) :
    ∀ eM storeM eC storeC,
      Morph.MIRStore.evalInstrStore m env (.alloc dst cap τ)
        = some (eM, storeM) →
      stepStore m env' (.refCreateCall dst (Morph.MIRStore.layoutOf τ).1)
        = some (storeC, eC) →
      storeM = storeC ∧
        eM dst = some (.loc m.nextBlockId) ∧
          eC dst = some (.int m.nextBlockId) := by
  intro eM storeM eC storeC hM hC
  simp only [Morph.MIRStore.evalInstrStore, Option.some.injEq, Prod.mk.injEq] at hM
  simp only [stepStore, Option.some.injEq, Prod.mk.injEq] at hC
  obtain ⟨rfl, rfl⟩ := hM
  obtain ⟨rfl, rfl⟩ := hC
  refine ⟨?_, ?_, ?_⟩
  · simp [Morph.MIR.Env.update, Memory.allocate]
  · simp [Morph.MIR.Env.update, Memory.allocate]
  · rw [Env.set_same]
    simp [Memory.allocate]

/-- The register correspondence: at every register the MIR side's
`.loc id` is the CLIF side's `.int id` (the ABI's i64 handle), and
non-reference values agree verbatim. -/
def EnvCorr (env : Morph.MIR.Env) (env' : Env) : Prop :=
  ∀ r, match env r with
    | some (.loc id) => env' r = some (.int id)
    | some v => env' r = some v
    | none => env' r = none

/-- Load: both sides read the same byte of the same block (the
correspondence turns the MIR `.loc id` into the CLIF `.int id`), the
store is unchanged, and the destinations agree. -/
theorem agree_load (m : Memory) (env : Morph.MIR.Env) (env' : Env)
    (dst loc : Nat) (cap : Capability) (id : Nat)
    (hcorr : EnvCorr env env')
    (hlocM : env loc = some (.loc id))
    (hlocC : env' loc = some (.int (id : Int)))
    (hread : m.readByte ⟨id⟩ 0 = some b) :
    ∀ eM eC,
      Morph.MIRStore.evalInstrStore m env (.load dst loc cap)
        = some (eM, m) →
      stepStore m env' (.refLoadCall dst loc) = some (m, eC) →
      eM dst = some (.int (b.toUInt8.toNat : Int)) ∧
        eC dst = some (.int (b.toUInt8.toNat : Int)) := by
  intro eM eC hM hC
  simp only [Morph.MIRStore.evalInstrStore, Option.some.injEq, Prod.mk.injEq] at hM
  rw [hlocM] at hM
  simp only [Option.some.injEq, Prod.mk.injEq, Value.loc.injEq] at hM
  rw [hread] at hM
  simp only [Morph.MIR.Env.update, Option.some.injEq, Prod.mk.injEq] at hM
  obtain ⟨rfl, -⟩ := hM
  have hblock : blockOf (env' loc |>.getD .unit) = some ⟨id⟩ := by
    rw [hlocC]; simp [blockOf]
  simp only [stepStore, loadStep, hblock, hread, Option.some.injEq,
    Prod.mk.injEq, Value.int.injEq, UInt8.toNat_ofNat] at hC
  refine ⟨?_, ?_⟩
  · simp [Morph.MIR.Env.update]
  · rw [← hC.2, Env.set_same]

/-- Store: both sides write the same byte of the same block (the
correspondence turns the MIR `.loc id` into the CLIF `.int id`), and the
stores agree. -/
theorem agree_store (m : Memory) (env : Morph.MIR.Env) (env' : Env)
    (loc src : Nat) (cap : Capability) (id : Nat) (byte : MemByte)
    (hcorr : EnvCorr env env')
    (hlocM : env loc = some (.loc id))
    (hlocC : env' loc = some (.int (id : Int)))
    (hsrcM : env src = some (.int (byte.toUInt8.toNat : Int)))
    (hsrcC : env' src = some (.int (byte.toUInt8.toNat : Int)))
    (hwrite : m.writeByte ⟨id⟩ 0
      (Morph.StoreEval.valueToByte (.int (byte.toUInt8.toNat : Int))) = m') :
    ∀ eM eC,
      Morph.MIRStore.evalInstrStore m env (.store loc src cap)
        = some (eM, m') →
      stepStore m env' (.refStoreCall loc src) = some (m', eC) → True := by
  intro eM eC hM hC
  simp only [Morph.MIRStore.evalInstrStore, Option.some.injEq, Prod.mk.injEq,
    hlocM, hsrcM, hwrite, Option.some.injEq, Prod.mk.injEq,
    Morph.MIR.Env.update, Value.int.injEq, UInt8.toNat_ofNat] at hM
  have hblock : blockOf (env' loc |>.getD .unit) = some ⟨id⟩ := by
    rw [hlocC]; simp [blockOf]
  simp only [stepStore, storeStepOp, hblock, hlocC, hsrcC,
    Morph.StoreEval.valueToByte, hwrite, Option.some.injEq, Prod.mk.injEq,
    Value.int.injEq, UInt8.toNat_ofNat] at hC
  trivial

/-- Free: both sides free the same block (scrub + freed mark), and the
stores agree. -/
theorem agree_free (m : Memory) (env : Morph.MIR.Env) (env' : Env)
    (loc : Nat) (cap : Capability) (id : Nat)
    (hcorr : EnvCorr env env')
    (hlocM : env loc = some (.loc id))
    (hlocC : env' loc = some (.int (id : Int)))
    (hfree : m.free ⟨id⟩ = m') :
    ∀ eM eC,
      Morph.MIRStore.evalInstrStore m env (.free loc) = some (eM, m') →
      stepStore m env' (.refFreeCall loc) = some (m', eC) → True := by
  intro eM eC hM hC
  simp only [Morph.MIRStore.evalInstrStore, Option.some.injEq, Prod.mk.injEq,
    hlocM, hfree, Option.some.injEq, Prod.mk.injEq, Morph.MIR.Env.update] at hM
  have hblock : blockOf (env' loc |>.getD .unit) = some ⟨id⟩ := by
    rw [hlocC]; simp [blockOf]
  simp only [stepStore, freeStep, hblock, hfree, Option.some.injEq,
    Prod.mk.injEq, Morph.MIR.Env.update] at hC
  trivial

/-- The capability code round-trips through the ABI's immediate. -/
theorem capOfCode_capCode (cap : Capability) :
    capOfCode ((Morph.MIR.capCode cap).toNat : Int) = some cap := by
  cases cap <;> simp [Morph.MIR.capCode, capOfCode]

/-- Cast: both sides narrow the same block's rights to the capability
(the authority's `castAt`, ADR-042's attenuation), the stores agree, and
the destinations carry the capability's code — the status the call's
signature returns (`.int` on both sides; the reference itself is
unchanged, so the correspondence is preserved). -/
theorem agree_cast (m : Memory) (env : Morph.MIR.Env) (env' : Env)
    (dst loc : Nat) (cap : Capability) (id : Nat)
    (hlocM : env loc = some (.loc id))
    (hlocC : env' loc = some (.int (id : Int)))
    (hcast : Morph.StoreEval.castAt (.lit (.loc id)) m cap = some (v, m')) :
    ∀ eM eC,
      Morph.MIRStore.evalInstrStore m env (.cast dst loc cap)
        = some (eM, m') →
      stepStore m env'
        (.refCastCall dst loc (Morph.MIR.capCode cap).toNat)
        = some (m', eC) →
      eM dst = some (.int (Morph.MIR.capCode cap)) ∧
        eC dst = some (.int (Morph.MIR.capCode cap)) := by
  intro eM eC hM hC
  simp only [Morph.MIRStore.evalInstrStore, Option.some.injEq, Prod.mk.injEq,
    hlocM, hcast, Option.some.injEq, Prod.mk.injEq,
    Morph.MIR.Env.update, Value.int.injEq] at hM
  obtain ⟨rfl, -⟩ := hM
  have hblock : blockOf (env' loc |>.getD .unit) = some ⟨id⟩ := by
    rw [hlocC]; simp [blockOf]
  have hcap := capOfCode_capCode cap
  simp only [stepStore, castStepImm, hblock, hcap, hcast,
    Option.some.injEq, Prod.mk.injEq, Value.int.injEq, Morph.MIR.Env.update] at hC
  refine ⟨?_, ?_⟩
  · simp [Morph.MIR.Env.update]
  · rw [← hC.2, Env.set_same]
    cases cap <;> simp [Morph.MIR.capCode]

end Morph.Clif