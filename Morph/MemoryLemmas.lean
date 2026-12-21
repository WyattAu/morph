/- Copyright 2024-2025 The Morph Project Authors
SPDX-License-Identifier: Apache-2.0 -/

import Morph.Memory
import Morph.StoreEval

/-!
# Memory preservation lemmas

The block-level facts and the allocation, free, write and cast
preservation theorems, split out of `Morph.Proofs.Memory.Safety` so that
production modules (the store steps) can import them without importing
the evaluation-preservation proofs. The namespace stays
`Morph.Proofs.Memory` so call sites do not change.

This module is the interface layer of LEAN-PKG LP-9: store modules
import it, never `Safety` itself.
-/

open Morph

namespace Morph.Proofs.Memory

/-! ## Block-level facts -/

/-- Writes preserve the byte-array size. -/
theorem write_bytes_size (b : Block) (off : Nat) (v : MemByte) :
    (Block.write b off v).bytes.size = b.bytes.size := by
  unfold Block.write
  split
  · simp [Array.size_setIfInBounds]
  · rfl

/-- Writes preserve the block state. -/
theorem write_state (b : Block) (off : Nat) (v : MemByte) :
    (Block.write b off v).state = b.state := by
  unfold Block.write
  split <;> rfl

/-- Writes preserve the size field. -/
theorem write_size (b : Block) (off : Nat) (v : MemByte) :
    (Block.write b off v).size = b.size := by
  unfold Block.write
  split <;> rfl

/-- Writes preserve backing. -/
theorem write_backed (b : Block) (off : Nat) (v : MemByte)
    (h : Memory.blockBacked b = true) :
    Memory.blockBacked (Block.write b off v) = true := by
  have ha : (Block.write b off v).isAllocated = b.isAllocated := by
    simp only [Block.isAllocated, write_state b off v]
  have hs := write_bytes_size b off v
  have hz := write_size b off v
  simp only [Memory.blockBacked, ha, hs, hz]
  exact h

/-- Writes into allocated blocks preserve the scrub clause (vacuously:
an allocated block is not freed). -/
theorem write_scrubbed_of_allocated (b : Block) (off : Nat) (v : MemByte)
    (h : b.isAllocated = true) :
    Memory.blockScrubbed (Block.write b off v) = true := by
  -- No `LawfulBEq BlockState` instance exists (and none is added, to keep
  -- the change surface minimal), so the allocated premise is discharged
  -- by casing on the state instead of bridging `==` to `=`.
  have hs := write_state b off v
  have hbeq : (BlockState.freed == BlockState.allocated) = false := rfl
  have hf : (Block.write b off v).isFreed = false := by
    simp only [Block.isFreed, hs, Block.isAllocated] at h ⊢
    cases st : b.state with
    | allocated => rfl
    | freed =>
      rw [st, hbeq] at h
      exact Bool.noConfusion h
  simp only [Memory.blockScrubbed, hf, Bool.not_false, Bool.true_or]

/-- `make` fixes the state to allocated. -/
theorem make_state (id : Core.BlockId) (size alignment : Nat) :
    (Block.make id size alignment).state = BlockState.allocated := rfl

/-- Fresh blocks are backed. -/
theorem make_backed (id : Core.BlockId) (size alignment : Nat) :
    Memory.blockBacked (Block.make id size alignment) = true := by
  simp [Memory.blockBacked, Block.make, Block.isAllocated]

/-- Fresh blocks satisfy the scrub clause (vacuously: allocated). -/
theorem make_scrubbed (id : Core.BlockId) (size alignment : Nat) :
    Memory.blockScrubbed (Block.make id size alignment) = true := by
  have hf : (Block.make id size alignment).isFreed = false := by
    simp only [Block.isFreed, make_state]
    rfl
  simp only [Memory.blockScrubbed, hf, Bool.not_false, Bool.true_or]

/-- `freeBlock` fixes the state to freed. -/
theorem freeBlock_state (b : Block) :
    (Block.freeBlock b).state = BlockState.freed := rfl

/-- Freed blocks are backed (vacuously: not allocated). Needs no
premise — the state flip alone discharges it. -/
theorem freeBlock_backed (b : Block) :
    Memory.blockBacked (Block.freeBlock b) = true := by
  have h1 : (Block.freeBlock b).isAllocated = false := by
    simp only [Block.isAllocated, freeBlock_state]
    rfl
  simp only [Memory.blockBacked, h1, Bool.not_false, Bool.true_or]

/-- Freed blocks are scrubbed (by construction: bytes are replaced
with `undef`). Needs no premise — this is the payoff of
scrub-in-`free`. -/
theorem freeBlock_scrubbed (b : Block) :
    Memory.blockScrubbed (Block.freeBlock b) = true := by
  have h1 : (Block.freeBlock b).isFreed = true := by
    simp only [Block.isFreed, freeBlock_state]
    rfl
  have h2 : (Block.freeBlock b).bytes =
      Array.replicate b.size MemByte.undef := rfl
  simp only [Memory.blockScrubbed, h1, Bool.not_true, Bool.false_or, h2]
  rw [Array.all_replicate]
  split <;> rfl

/-! ## List transport helpers -/

/-- Pointwise Bool transport under `List.all`. -/
theorem all_mono {p q : α → Bool} (l : List α)
    (h : ∀ x ∈ l, p x = true → q x = true)
    (hall : l.all p = true) : l.all q = true := by
  rw [List.all_eq_true] at hall ⊢
  exact fun x hx => h x hx (hall x hx)

/-- `updateBlock` preserves any block predicate the installed block
satisfies. -/
theorem updateBlock_all (P : Block → Bool) (b : Block)
    (hPb : P b = true) (bs : List (Core.BlockId × Block)) (id : Core.BlockId)
    (hall : (bs.all fun p => P p.2) = true) :
    ((Memory.updateBlock bs id b).all fun p => P p.2) = true := by
  induction bs with
  | nil => rfl
  | cons hd tl ih =>
    obtain ⟨bid, b'⟩ := hd
    unfold Memory.updateBlock at *
    simp only [List.map_cons, List.all_cons, Bool.and_eq_true] at hall ⊢
    by_cases heq : bid == id
    · rw [if_pos heq] at ⊢
      exact ⟨hPb, ih hall.2⟩
    · rw [if_neg heq] at ⊢
      exact ⟨hall.1, ih hall.2⟩

/-- `updateBlock` preserves id freshness (the installed pair reuses a
numeral already below the cursor). -/
theorem updateBlock_ids (bs : List (Core.BlockId × Block)) (id : Core.BlockId)
    (b : Block) (n : Nat)
    (hall : (bs.all fun p => decide (p.1.id < n)) = true) :
    ((Memory.updateBlock bs id b).all fun p =>
      decide (p.1.id < n)) = true := by
  induction bs with
  | nil => rfl
  | cons hd tl ih =>
    obtain ⟨bid, b'⟩ := hd
    unfold Memory.updateBlock at *
    simp only [List.map_cons, List.all_cons, Bool.and_eq_true] at hall ⊢
    by_cases heq : bid == id
    · rw [if_pos heq] at ⊢
      have hid : bid = id := by simpa using heq
      rw [hid] at hall
      exact ⟨hall.1, ih hall.2⟩
    · rw [if_neg heq] at ⊢
      exact ⟨hall.1, ih hall.2⟩

/-- Freshness bounds step upward with the cursor. -/
theorem lt_succ_dec {a b : Nat} (h : decide (a < b) = true) :
    decide (a < b + 1) = true := by
  rw [decide_eq_true_eq]
  have h' := of_decide_eq_true h
  omega

/-! ## Memory-level preservation (the S6 exit) -/

/-- Allocation preserves `HeapSafe`. -/
theorem allocate_preserves (m : Memory) (size alignment : Nat)
    (h : Memory.HeapSafe m) : Memory.HeapSafe (m.allocate size alignment).1 := by
  obtain ⟨hb, hs, hi⟩ := h
  -- Kernel-computed projections (`rfl` proves them; tactics cannot see
  -- through the `let`s and record projections, so they are rewritten).
  have e : ((m.allocate size alignment).1).blocks =
      (({ id := m.nextBlockId },
        Block.make { id := m.nextBlockId } size alignment) ::
        m.blocks) := rfl
  have en : ((m.allocate size alignment).1).nextBlockId =
      m.nextBlockId + 1 := rfl
  unfold Memory.HeapSafe Memory.idsFresh
  rw [e, en]
  simp only [List.all_cons, Bool.and_eq_true]
  exact ⟨⟨make_backed _ _ _, hb⟩,
    ⟨make_scrubbed _ _ _, hs⟩,
    ⟨by simp,
      all_mono _ (fun _ hx hlt => lt_succ_dec hlt) hi⟩⟩

/-- Freeing preserves `HeapSafe` — unconditionally, via the two
premise-free `freeBlock_*` lemmas. -/
theorem free_preserves (m : Memory) (id : Core.BlockId)
    (h : Memory.HeapSafe m) : Memory.HeapSafe (m.free id) := by
  obtain ⟨hb, hs, hi⟩ := h
  unfold Memory.free
  split
  · rename_i block hfind
    have e : ({ m with blocks :=
        Memory.updateBlock m.blocks id (Block.freeBlock block) } :
        Memory).blocks =
        Memory.updateBlock m.blocks id (Block.freeBlock block) := rfl
    unfold Memory.HeapSafe
    rw [e]
    exact ⟨updateBlock_all _ _ (freeBlock_backed _) _ _ hb,
      updateBlock_all _ _ (freeBlock_scrubbed _) _ _ hs,
      updateBlock_ids _ _ _ _ hi⟩
  · exact ⟨hb, hs, hi⟩

/-- A found block satisfies any block predicate the pool satisfies. -/
theorem findBlock?_all {bs : List (Core.BlockId × Block)} {id : Core.BlockId}
    {b : Block} (P : Block → Bool) (hf : Memory.findBlock? bs id = some b)
    (hall : (bs.all fun p => P p.2) = true) : P b = true := by
  induction bs with
  | nil => simp [Memory.findBlock?] at hf
  | cons hd tl ih =>
      obtain ⟨bid, b'⟩ := hd
      unfold Memory.findBlock? at hf
      simp only [List.find?_cons] at hf
      simp only [List.all_cons, Bool.and_eq_true] at hall
      split at hf
      · have h2 : b' = b := by simpa using hf
        subst h2
        exact hall.1
      · exact ih hf hall.2

/-- Writing preserves `HeapSafe`: the written block stays backed (writes
preserve backing), stays scrubbed (only allocated blocks are written,
and an allocated block's scrub clause is vacuous), and every id stays
below the cursor. -/
theorem writeByte_preserves (m : Memory) (id : Core.BlockId) (off : Nat)
    (byte : MemByte) (h : Memory.HeapSafe m) :
    Memory.HeapSafe (m.writeByte id off byte) := by
  obtain ⟨hb, hs, hi⟩ := h
  unfold Memory.writeByte
  split
  · rename_i block hfind
    split
    · rename_i hcond
      have halloc : block.isAllocated = true :=
        (Bool.and_eq_true ..).mp ((Bool.and_eq_true ..).mp hcond |>.1) |>.1
      have e : ({ m with blocks :=
          Memory.updateBlock m.blocks id (Block.write block off byte) } :
          Memory).blocks =
          Memory.updateBlock m.blocks id (Block.write block off byte) := rfl
      unfold Memory.HeapSafe
      rw [e]
      exact ⟨updateBlock_all _ _ (write_backed _ _ _
          (findBlock?_all _ hfind hb)) _ _ hb,
        updateBlock_all _ _ (write_scrubbed_of_allocated _ _ _ halloc) _ _ hs,
        updateBlock_ids _ _ _ _ hi⟩
    · exact ⟨hb, hs, hi⟩
  · exact ⟨hb, hs, hi⟩

/-! ## Evaluator-level preservation (the store fragment)

The per-operation lemmas above compose through the store evaluator: a
`RefStmts` run preserves `HeapSafe`.
-/

/-- A rights-only update keeps backing. -/
theorem blockBacked_rights (b : Block) (r : List Core.Capability) :
    Memory.blockBacked { b with rights := r } = Memory.blockBacked b := rfl

/-- A rights-only update keeps scrubbing. -/
theorem blockScrubbed_rights (b : Block) (r : List Core.Capability) :
    Memory.blockScrubbed { b with rights := r } = Memory.blockScrubbed b := rfl

/-- The cast preserves `HeapSafe`: it changes only the rights record. -/
theorem castAt_heapSafe {av : Morph.Syntax.Expr} {m : Memory} {cap : Morph.Core.Capability}
    {v : Morph.Syntax.Expr} {m' : Memory} (hs : Memory.HeapSafe m)
    (h : Morph.StoreEval.castAt av m cap = some (v, m')) : Memory.HeapSafe m' := by
  obtain ⟨-, hm⟩ := Morph.StoreEval.castAt_spec h
  rcases hm with rfl | ⟨id0, b0, hav0, hb0, hcont, rfl⟩
  · exact hs
  · obtain ⟨hb, hsc, hi⟩ := hs
    refine ⟨updateBlock_all _ _ ?_ _ _ hb, updateBlock_all _ _ ?_ _ _ hsc,
      updateBlock_ids _ _ _ _ hi⟩
    · rw [blockBacked_rights]
      exact findBlock?_all Memory.blockBacked hb0 hb
    · rw [blockScrubbed_rights]
      exact findBlock?_all Memory.blockScrubbed hb0 hsc

