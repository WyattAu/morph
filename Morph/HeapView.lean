/- Copyright 2024-2025 The Morph Project Authors
SPDX-License-Identifier: Apache-2.0
-/

import Morph.Runtime
import Morph.Memory

/-!
# The heap view: `Runtime.Heap` as a view of `Memory`

ADR-037 declares `Memory.lean` the authoritative store. `Runtime.Heap`
(the `stepActor` threading type) stays as a legacy view until the actor
fragment grows memory-touching members; this module is the agreement
relation between them and the proof that the heap's operations track
the memory's:

* `HeapView h m` — the heap entry `(bid, hb)` corresponds to a memory
  block with the same id, the same size, and the alive flag matching the
  allocation state; the id schemes agree (`h.length = m.nextBlockId`,
  the two allocators' fresh-id sources); the memory's ids are distinct
  and below the fresh id (so a found block is THE block).
* `heapAlloc_view` / `heapFree_view` — allocation and deallocation
  preserve the view.

The third model (`Specs/MemoryModel`) is already a projection of
`Memory` (`project : Morph.Memory → Memory` in its Lemmas) — the
classification ADR-037 asks for is therefore: MemoryModel is
*downstream* of the authority, not a rival.
-/

namespace Morph.HeapView

open Morph.Runtime Morph.Memory

/-- The heap view: the heap is the alloc/free view of the memory.

* The id schemes agree: the heap's next fresh id (`h.length` — the
  allocator's source) is the memory's `nextBlockId`.
* Every heap entry has a memory block with the same id, the same size,
  and the alive flag matching the allocation state.
* The memory's block ids are distinct and below the fresh id — the
  well-formedness that makes a found block THE block. -/
def HeapView (h : Heap) (m : Memory) : Prop :=
  h.length = m.nextBlockId ∧
  (∀ p ∈ h, ∃ b : Block, (p.1, b) ∈ m.blocks ∧ p.2.size = b.size ∧
    (p.2.alive = true ↔ b.state = BlockState.allocated)) ∧
  (m.blocks.map Prod.fst).Nodup ∧
  (∀ p ∈ m.blocks, p.1.id < m.nextBlockId)

/-! ## The block-list tools -/

/-- A block found by id is a member at that id. -/
theorem mem_of_findBlock? {blocks : List (Core.BlockId × Block)}
    {id : Core.BlockId} {b : Block} (h : findBlock? blocks id = some b) :
    (id, b) ∈ blocks := by
  induction blocks with
  | nil => exact absurd h (by simp [findBlock?])
  | cons x xs ih =>
      obtain ⟨bid, b0⟩ := x
      unfold findBlock? at h
      simp only [List.find?_cons] at h
      split at h
      · rename_i hbeq
        have h2 : b0 = b := by simpa using h
        subst h2
        have hbid : bid = id := beq_iff_eq.mp hbeq
        subst hbid
        exact List.mem_cons.mpr (Or.inl rfl)
      · exact List.mem_cons.mpr (Or.inr (ih h))

/-- A member is found (some block). -/
theorem findBlock?_isSome_of_mem {blocks : List (Core.BlockId × Block)}
    {id : Core.BlockId} {b : Block} (h : (id, b) ∈ blocks) :
    ∃ b', findBlock? blocks id = some b' := by
  cases hf : blocks.find? (fun x => x.1 == id) with
  | none =>
      rw [List.find?_eq_none] at hf
      exact absurd (by simp) (hf (id, b) h)
  | some x => exact ⟨x.2, by unfold findBlock?; rw [hf]; rfl⟩

/-- Distinct ids: two members with equal ids are equal. -/
theorem eq_of_mem_of_id_eq {blocks : List (Core.BlockId × Block)}
    (hnd : (blocks.map Prod.fst).Nodup) :
    ∀ {q1 q2 : Core.BlockId × Block}, q1 ∈ blocks → q2 ∈ blocks →
      q1.1 = q2.1 → q1 = q2 := by
  induction blocks with
  | nil => intro q1 q2 h1; exact absurd h1 (by simp)
  | cons x xs ih =>
      intro q1 q2 h1 h2 hid
      rw [List.map_cons, List.nodup_cons] at hnd
      obtain ⟨hxnot, hnd'⟩ := hnd
      rcases List.mem_cons.mp h1 with h1 | h1 <;>
        rcases List.mem_cons.mp h2 with h2 | h2
      · rw [h1, h2]
      · rw [h1] at hid
        exact absurd (hid ▸ List.mem_map_of_mem h2) hxnot
      · rw [h2] at hid
        exact absurd (hid.symm ▸ List.mem_map_of_mem h1) hxnot
      · exact ih hnd' h1 h2 hid

/-- The matching entry of an update is present. -/
theorem mem_updateBlock_matching {blocks : List (Core.BlockId × Block)}
    {id : Core.BlockId} {newBlock : Block} {q : Core.BlockId × Block}
    (hq : q ∈ blocks) (hmatch : (q.1 == id) = true) :
    (id, newBlock) ∈ updateBlock blocks id newBlock := by
  unfold updateBlock
  exact List.mem_map.mpr ⟨q, hq, by
    rcases q with ⟨qid, qb⟩
    simp only [Prod.fst] at hmatch ⊢
    rw [hmatch]
    rfl⟩

/-- A non-matching entry survives an update unchanged. -/
theorem mem_updateBlock_survives {blocks : List (Core.BlockId × Block)}
    {id : Core.BlockId} {newBlock : Block} {q : Core.BlockId × Block}
    (hq : q ∈ blocks) (hne : (q.1 == id) = false) :
    q ∈ updateBlock blocks id newBlock := by
  unfold updateBlock
  exact List.mem_map.mpr ⟨q, hq, by
    rcases q with ⟨qid, qb⟩
    simp only [Prod.fst] at hne ⊢
    rw [hne]
    rfl⟩

/-! ## The view's preservation -/

/-- **Allocation preserves the view**. -/
theorem heapAlloc_view (h : Heap) (m : Memory) (size alignment : Nat)
    (hv : HeapView h m) :
    HeapView (heapAlloc h size).2 (allocate m size alignment).1 := by
  obtain ⟨hlen, hmem, hnd, hbound⟩ := hv
  refine ⟨?_, ?_, ?_, ?_⟩
  · simp [heapAlloc, allocate, hlen]
  · intro p hp
    simp only [heapAlloc, List.mem_cons] at hp
    rcases hp with rfl | hp
    · -- the fresh block: both allocators mint the same id
      refine ⟨Block.make ⟨m.nextBlockId⟩ size alignment, ?_, ?_, ?_, ?_⟩
      · simp [allocate, hlen]
      · simp [Block.make, hlen]
      · simp [Block.make]
      · simp [Block.make, BlockState.allocated]
    · obtain ⟨b, hb, hsize, halive⟩ := hmem p hp
      exact ⟨b, by simp [allocate]; exact Or.inr hb, hsize, halive⟩
  · -- distinct ids: the fresh id is above every old id
    simp only [allocate]
    rw [List.map_cons, List.nodup_cons]
    refine ⟨?_, hnd⟩
    intro hmem'
    obtain ⟨q, hq, hqid⟩ := List.mem_map.mp hmem'
    have hb := hbound q hq
    rw [hqid] at hb
    exact Nat.lt_irrefl _ hb
  · intro p hp
    simp only [allocate, List.mem_cons] at hp
    rcases hp with rfl | hp
    · exact Nat.lt_succ_self _
    · exact Nat.lt_succ_of_lt (hbound p hp)

/-- **Deallocation preserves the view**: the heap marks the block dead;
the memory frees THE block (the found one — uniqueness by distinct ids)
and both id schemes are untouched. -/
theorem heapFree_view (h : Heap) (m : Memory) (id : Core.BlockId)
    (hv : HeapView h m) :
    HeapView (heapFree h id) (Memory.free m id) := by
  obtain ⟨hlen, hmem, hnd, hbound⟩ := hv
  refine ⟨?_, ?_, ?_, ?_⟩
  · -- the id scheme: both operations keep it
    simp only [heapFree, Memory.free]
    cases hf : findBlock? m.blocks id with
    | none => simp [hlen]
    | some b => simp [hlen]
  · intro p hp
    simp only [heapFree, List.mem_map] at hp
    obtain ⟨q, hq, hpq⟩ := hp
    obtain ⟨qid, qb⟩ := q
    obtain ⟨b, hb, hsize, halive⟩ := hmem (qid, qb) hq
    have hb' : (qid, b) ∈ m.blocks := hb
    cases hf : findBlock? m.blocks id with
    | none =>
        -- no block with `id` is found — q's id cannot be `id`
        have hne : (qid == id) = false := by
          cases hb2 : (qid == id) with
          | false => rfl
          | true =>
              exfalso
              have hqid : qid = id := beq_iff_eq.mp hb2
              have hb'' : (id, b) ∈ m.blocks := hqid ▸ hb'
              obtain ⟨b', hb'⟩ := findBlock?_isSome_of_mem hb''
              rw [hf] at hb'
              exact absurd hb' (by simp)
        simp only [hne, Bool.false_eq_true, if_false] at hpq
        subst hpq
        refine ⟨b, ?_, hsize, ?_⟩
        · simp [Memory.free, hf]
          exact hb
        · simp [Memory.free, hf]
          exact halive
    | some bfound =>
        have hbmem : (id, bfound) ∈ m.blocks := mem_of_findBlock? hf
        cases hb2 : (qid == id) with
        | false =>
          -- a non-matching entry: unchanged
          simp only [hb2, Bool.false_eq_true, if_false] at hpq
          subst hpq
          refine ⟨b, ?_, hsize, ?_⟩
          · simp [Memory.free, hf]
            exact mem_updateBlock_survives hb hb2
          · simp [Memory.free, hf]
            exact halive
        | true =>
          -- the matching entry: the heap marks it dead, the memory
          -- frees it (THE block, by distinct ids)
          simp only [hb2, if_true] at hpq
          subst hpq
          have hqid : qid = id := beq_iff_eq.mp hb2
          have huniq : (qid, b) = (id, bfound) :=
            eq_of_mem_of_id_eq (blocks := m.blocks) hnd hb' hbmem hqid
          have hbEq : b = bfound := congrArg Prod.snd huniq
          rw [hbEq] at hsize
          refine ⟨Block.freeBlock bfound, ?_, ?_, ?_⟩
          · simp only [Memory.free, hf]
            rw [hqid]
            exact mem_updateBlock_matching hbmem (by simp)
          · simpa using hsize
          · simp [Block.freeBlock, BlockState.allocated, BlockState.freed]
  · -- distinct ids: the update keeps every id in place
    simp only [Memory.free]
    cases hf : findBlock? m.blocks id with
    | none => exact hnd
    | some b =>
        have hcomp : (Prod.fst ∘ fun q => if q.1 == id then
            (id, Block.freeBlock b) else q) = Prod.fst := by
          funext q
          rcases q with ⟨qid, qb⟩
          simp only [Function.comp]
          split
          · rename_i hbeq
            exact (beq_iff_eq.mp hbeq).symm
          · rfl
        unfold updateBlock
        rw [List.map_map, hcomp]
        exact hnd
  · -- the bound: free keeps nextBlockId and the ids
    intro p hp
    cases hf : findBlock? m.blocks id with
    | none =>
        simp only [Memory.free, hf] at hp ⊢
        exact hbound p hp
    | some b =>
        simp only [Memory.free, hf] at hp ⊢
        unfold updateBlock at hp
        obtain ⟨q, hq, hpq⟩ := List.mem_map.mp hp
        rw [← hpq]
        have hbq := hbound q hq
        rcases q with ⟨qid, qb⟩
        simp only at hbq ⊢
        split
        · rename_i hbeq
          have hqid : qid = id := beq_iff_eq.mp hbeq
          rw [hqid] at hbq
          exact hbq
        · exact hbq

/-- **Lookup agrees**: under the view a heap lookup resolves the same id
in the memory, with the same size and the alive/allocated correspondence
(the found block is THE block, by distinct ids). -/
theorem heapLookup_view (h : Heap) (m : Memory) (id : Core.BlockId)
    (hv : HeapView h m) {hb : HeapBlock} (hl : heapLookup h id = some hb) :
    ∃ b, m.getBlock? id = some b ∧ hb.size = b.size ∧
      (hb.alive = true ↔ b.state = BlockState.allocated) := by
  obtain ⟨hlen, hmem, hnd, hbound⟩ := hv
  unfold heapLookup at hl
  obtain ⟨q, hq, hqs⟩ := Option.map_eq_some_iff.mp hl
  obtain ⟨qid, qb⟩ := q
  simp only at hqs
  have hqmem : (qid, qb) ∈ h := List.mem_of_find?_eq_some hq
  have hqbeq : (qid == id) = true := by
    have := List.find?_some hq
    simpa using this
  have hqid : qid = id := beq_iff_eq.mp hqbeq
  obtain ⟨b, hb, hsize, halive⟩ := hmem (qid, qb) hqmem
  rw [hqid] at hb
  subst hqs
  obtain ⟨b', hb'⟩ := findBlock?_isSome_of_mem hb
  have hb'mem : (id, b') ∈ m.blocks := mem_of_findBlock? hb'
  have huniq : (id, b) = (id, b') := eq_of_mem_of_id_eq hnd hb hb'mem rfl
  have hbb : b = b' := congrArg Prod.snd huniq
  rw [hbb] at hsize halive
  exact ⟨b', by unfold Memory.getBlock?; exact hb', hsize, halive⟩

end Morph.HeapView
