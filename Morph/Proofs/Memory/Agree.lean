/- Copyright 2024-2025 The Morph Project Authors
SPDX-License-Identifier: Apache-2.0
-/

import Morph.Memory
import Morph.StoreEval
import Morph.Noninterference

/-!
# The store agreement — the two-axis groundwork (M3 slice 1)

D5's noninterference statement: two runs of the evaluator that agree on
the attacker-observable part of the state cannot be distinguished on
the attacker-observable part of the result. Two axes carry it:

- the **value axis** — the contexts agree on the attacker-visible
  bindings (`CtxAgreeLow`); the secret bindings may differ
  arbitrarily;
- the **state axis** — the stores agree on the policy-classified blocks
  (`MemAgree`); the hidden blocks may differ arbitrarily — the
  attacker's blind spot.

This slice lands the state axis's groundwork (`MemAgree` and the three
authority operations that preserve it) and the two-axis theorem over
the ref-free fragment: the frame lemma threads the store unchanged, so
any state-axis agreement the stores had survives trivially, and the
value axis (`eval_low_agree`, the reference axis over the first-order
fragment) carries the result. The executable boundary pins live in
`Morph/Tests/StoreEvalExec.lean` (the hidden byte differs, the value
does not).

**The next slice** (recorded): the store axis over the ref-full
fragment — the agreement induction over `evalStore`'s ref arms. The
groundwork here is what it consumes: `allocate` stays in lockstep on
equal id counters (the minted ids are equal and the fresh blocks are
identical), and `free`/`writeByte` preserve the agreement
unconditionally in the freed/written id. The static fragment question
(which ref targets may be trusted) is the slice's design decision.
-/

open Morph Morph.StoreEval Morph.Noninterference Morph.Executable

namespace Morph.Proofs.Memory.Agree

/-- The state-axis agreement: the id counters are equal (allocation
stays in lockstep) and every policy-classified block is found equal.
The hidden blocks (P = false) may differ arbitrarily. -/
def MemAgree (P : Core.BlockId → Bool) (m1 m2 : Memory) : Prop :=
  m1.nextBlockId = m2.nextBlockId ∧
  ∀ id, P id = true → Memory.getBlock? m1 id = Memory.getBlock? m2 id

/-! ## The list-level helpers -/

/-- A cons whose head id is not the query does not change the lookup. -/
theorem findBlock?_cons_ne {bs : List (Core.BlockId × Block)}
    {bid : Core.BlockId} {b : Block} {id : Core.BlockId} (hne : bid ≠ id) :
    Memory.findBlock? ((bid, b) :: bs) id = Memory.findBlock? bs id := by
  unfold Memory.findBlock?
  simp [hne]

/-- A cons whose head id is the query returns the head block. -/
theorem findBlock?_cons_self {bs : List (Core.BlockId × Block)}
    {bid : Core.BlockId} {b : Block} (id : Core.BlockId) (heq : bid = id) :
    Memory.findBlock? ((bid, b) :: bs) id = some b := by
  cases heq
  unfold Memory.findBlock?
  simp

/-- Updating block `id` does not disturb the lookup of another id. -/
theorem findBlock?_updateBlock_ne (bs : List (Core.BlockId × Block))
    (id id' : Core.BlockId) (b' : Block) (hne : id ≠ id') :
    Memory.findBlock? (Memory.updateBlock bs id b') id'
      = Memory.findBlock? bs id' := by
  induction bs with
  | nil => rfl
  | cons hd tl ih =>
      obtain ⟨bid, b0⟩ := hd
      by_cases hbid : (bid == id') = true
      · -- the head matches the query and is not the updated id
        have hne2 : (bid : Core.BlockId) ≠ id := by
          intro hcon
          rw [eq_of_beq hbid] at hcon
          exact hne hcon.symm
        have hhead : Memory.updateBlock ((bid, b0) :: tl) id b'
            = (bid, b0) :: Memory.updateBlock tl id b' := by
          unfold Memory.updateBlock
          simp only [List.map_cons]
          show ((if (bid == id) = true then (id, b') else (bid, b0)) ::
              Memory.updateBlock tl id b') = _
          rw [if_neg (by simpa using hne2)]
          rfl
        rw [hhead]
        simp [Memory.findBlock?, hbid]
      · -- the head misses the query
        by_cases hb : (bid == id) = true
        · -- the head is replaced by (id, b'), which also misses the query
          have hhead : Memory.updateBlock ((bid, b0) :: tl) id b'
              = (id, b') :: Memory.updateBlock tl id b' := by
            unfold Memory.updateBlock
            simp only [List.map_cons]
            show ((if (bid == id) = true then (id, b') else (bid, b0)) ::
                Memory.updateBlock tl id b') = _
            rw [if_pos hb]
            rfl
          rw [hhead,
              findBlock?_cons_ne (bid := id) (b := b') (id := id') hne,
              findBlock?_cons_ne (bid := bid) (b := b0) (id := id')
                (by simpa using hbid)]
          exact ih
        · -- the head is unchanged and misses the query
          have hhead : Memory.updateBlock ((bid, b0) :: tl) id b'
              = (bid, b0) :: Memory.updateBlock tl id b' := by
            unfold Memory.updateBlock
            simp only [List.map_cons]
            show ((if (bid == id) = true then (id, b') else (bid, b0)) ::
                Memory.updateBlock tl id b') = _
            rw [if_neg (by simpa using hb)]
            rfl
          rw [hhead,
              findBlock?_cons_ne (bid := bid) (b := b0) (id := id')
                (by simpa using hbid),
              findBlock?_cons_ne (bid := bid) (b := b0) (id := id')
                (by simpa using hbid)]
          exact ih

/-- Updating a found block makes the lookup return the new block. -/
theorem findBlock?_updateBlock_self (bs : List (Core.BlockId × Block))
    (id : Core.BlockId) (b' : Block)
    (hfound : ∃ b, Memory.findBlock? bs id = some b) :
    Memory.findBlock? (Memory.updateBlock bs id b') id = some b' := by
  induction bs with
  | nil =>
      obtain ⟨b, hb⟩ := hfound
      simp [Memory.findBlock?] at hb
  | cons hd tl ih =>
      obtain ⟨bid, b0⟩ := hd
      by_cases h : (bid == id) = true
      · -- the head is replaced and matches
        have hhead : Memory.updateBlock ((bid, b0) :: tl) id b'
            = (id, b') :: Memory.updateBlock tl id b' := by
          unfold Memory.updateBlock
          simp only [List.map_cons]
          show ((if (bid == id) = true then (id, b') else (bid, b0)) ::
              Memory.updateBlock tl id b') = _
          rw [if_pos h]
          rfl
        rw [hhead]
        exact findBlock?_cons_self id rfl
      · -- the head is unchanged and misses
        have hne : (bid : Core.BlockId) ≠ id := by simpa using h
        have hhead : Memory.updateBlock ((bid, b0) :: tl) id b'
            = (bid, b0) :: Memory.updateBlock tl id b' := by
          unfold Memory.updateBlock
          simp only [List.map_cons]
          show ((if (bid == id) = true then (id, b') else (bid, b0)) ::
              Memory.updateBlock tl id b') = _
          rw [if_neg (by simpa using h)]
          rfl
        rw [hhead, findBlock?_cons_ne hne]
        have htl : ∃ b, Memory.findBlock? tl id = some b := by
          obtain ⟨b, hb⟩ := hfound
          refine ⟨b, ?_⟩
          rw [← findBlock?_cons_ne hne]
          exact hb
        exact ih htl

/-! ## The authority operations, lookup-wise -/

/-- Freeing preserves the id counter. -/
theorem free_nextBlockId (m : Memory) (id : Core.BlockId) :
    (m.free id).nextBlockId = m.nextBlockId := by
  unfold Memory.free
  split
  · rfl
  · rfl

/-- Writing preserves the id counter. -/
theorem writeByte_nextBlockId (m : Memory) (id : Core.BlockId) (off : Nat)
    (byte : MemByte) :
    (m.writeByte id off byte).nextBlockId = m.nextBlockId := by
  unfold Memory.writeByte
  split
  · split
    · rfl
    · rfl
  · rfl

/-- Freeing a found block makes its lookup return the scrubbed block. -/
theorem getBlock?_free_eq (m : Memory) (id : Core.BlockId) (b : Block)
    (hfound : Memory.getBlock? m id = some b) :
    Memory.getBlock? (m.free id) id = some (Block.freeBlock b) := by
  have hf : Memory.findBlock? m.blocks id = some b := hfound
  unfold Memory.free Memory.getBlock?
  rw [hf]
  dsimp only
  exact findBlock?_updateBlock_self m.blocks id (Block.freeBlock b) ⟨b, hf⟩

/-- Freeing preserves every other id's lookup. -/
theorem getBlock?_free_ne (m : Memory) (id id' : Core.BlockId) (hne : id ≠ id') :
    Memory.getBlock? (m.free id) id' = Memory.getBlock? m id' := by
  cases hb : Memory.findBlock? m.blocks id with
  | none => simp [Memory.free, Memory.getBlock?, hb]
  | some b1 =>
      unfold Memory.free Memory.getBlock?
      simp only [hb]
      rw [findBlock?_updateBlock_ne m.blocks id id' (Block.freeBlock b1) hne]

/-- Writing a gate-passing block makes its lookup return the written
block. -/
theorem getBlock?_writeByte_eq (m : Memory) (id : Core.BlockId) (off : Nat)
    (byte : MemByte) (b : Block)
    (hfound : Memory.getBlock? m id = some b)
    (hgate : (b.isAllocated && b.canWrite && off < b.size) = true) :
    Memory.getBlock? (m.writeByte id off byte) id
      = some (Block.write b off byte) := by
  have hf : Memory.findBlock? m.blocks id = some b := hfound
  unfold Memory.writeByte Memory.getBlock?
  rw [hf]
  dsimp only
  rw [if_pos hgate]
  dsimp only
  exact findBlock?_updateBlock_self m.blocks id (Block.write b off byte) ⟨b, hf⟩

/-- Writing preserves every other id's lookup. -/
theorem getBlock?_writeByte_ne (m : Memory) (id id' : Core.BlockId) (off : Nat)
    (byte : MemByte) (hne : id ≠ id') :
    Memory.getBlock? (m.writeByte id off byte) id' = Memory.getBlock? m id' := by
  cases hb : Memory.findBlock? m.blocks id with
  | none => simp [Memory.writeByte, Memory.getBlock?, hb]
  | some b1 =>
      unfold Memory.writeByte Memory.getBlock?
      simp only [hb]
      split
      · dsimp only
        rw [findBlock?_updateBlock_ne m.blocks id id'
          (Block.write b1 off byte) hne]
      · rfl

/-! ## The authority operations preserve the agreement -/

/-- Allocation stays in lockstep: equal counters mint the same fresh id
with an identical fresh block, and every other policy block's lookup
falls through to the tails. -/
theorem MemAgree_allocate (P : Core.BlockId → Bool) (m1 m2 : Memory)
    (size alignment : Nat) (hag : MemAgree P m1 m2) :
    MemAgree P (m1.allocate size alignment).1 (m2.allocate size alignment).1
      ∧ (m1.allocate size alignment).2 = (m2.allocate size alignment).2 := by
  obtain ⟨hctr, hfind⟩ := hag
  simp only [Memory.allocate, MemAgree]
  rw [hctr]
  refine ⟨⟨rfl, ?_⟩, rfl⟩
  intro id' hid'
  simp only [Memory.getBlock?]
  by_cases hmatch : (({ id := m2.nextBlockId } : Core.BlockId) == id') = true
  · -- the fresh block: both heads are identical and match
    rw [findBlock?_cons_self id' (eq_of_beq hmatch),
        findBlock?_cons_self id' (eq_of_beq hmatch)]
  · -- the heads miss: fall through to the tails
    have hne : ({ id := m2.nextBlockId } : Core.BlockId) ≠ id' := by
      simpa using hmatch
    rw [findBlock?_cons_ne hne, findBlock?_cons_ne hne]
    exact hfind id' hid'

/-- Freeing preserves the agreement — unconditionally in the freed id:
for a policy block the two runs found the same block (or neither found
one) and scrub identical bytes; any other policy block's lookup is
untouched. -/
theorem MemAgree_free (P : Core.BlockId → Bool) (m1 m2 : Memory)
    (id : Core.BlockId) (hag : MemAgree P m1 m2) :
    MemAgree P (m1.free id) (m2.free id) := by
  obtain ⟨hctr, hfind⟩ := hag
  unfold MemAgree
  rw [free_nextBlockId, free_nextBlockId]
  refine ⟨hctr, ?_⟩
  intro id' hid'
  by_cases hpid : (id == id') = true
  · -- the freed id is itself a policy block
    have hieq : id = id' := eq_of_beq hpid
    subst hieq
    have hres : Memory.findBlock? m1.blocks id = Memory.findBlock? m2.blocks id :=
      hfind id hid'
    cases h1 : Memory.findBlock? m1.blocks id with
    | none =>
        -- neither memory holds the block: both frees are no-ops
        have h2 : Memory.findBlock? m2.blocks id = none := by
          rw [← hres]; exact h1
        simp [Memory.free, Memory.getBlock?, h1, h2]
    | some b =>
        -- both runs scrub the same block
        have h2 : Memory.getBlock? m2 id = some b := by
          show Memory.findBlock? m2.blocks id = some b
          rw [← hres]; exact h1
        have h1' : Memory.getBlock? m1 id = some b := h1
        rw [getBlock?_free_eq m1 id b h1', getBlock?_free_eq m2 id b h2]
  · -- the freed id is not the query: the query's lookup is untouched
    have hne : id ≠ id' := by
      intro hcon; rw [hcon] at hpid; simp at hpid
    rw [getBlock?_free_ne m1 id id' hne, getBlock?_free_ne m2 id id' hne]
    exact hfind id' hid'

/-- Writing preserves the agreement — unconditionally in the written
id: for a policy block the two runs hold the same block, so the gate
decides identically and the write lands identical bytes; any other
policy block's lookup is untouched. -/
theorem MemAgree_writeByte (P : Core.BlockId → Bool) (m1 m2 : Memory)
    (id : Core.BlockId) (off : Nat) (byte : MemByte) (hag : MemAgree P m1 m2) :
    MemAgree P (m1.writeByte id off byte) (m2.writeByte id off byte) := by
  obtain ⟨hctr, hfind⟩ := hag
  unfold MemAgree
  rw [writeByte_nextBlockId, writeByte_nextBlockId]
  refine ⟨hctr, ?_⟩
  intro id' hid'
  by_cases hpid : (id == id') = true
  · -- the written id is itself a policy block: same block, same gate
    have hieq : id = id' := eq_of_beq hpid
    subst hieq
    have hres : Memory.findBlock? m1.blocks id = Memory.findBlock? m2.blocks id :=
      hfind id hid'
    cases h1 : Memory.findBlock? m1.blocks id with
    | none =>
        -- neither memory holds the block: both writes are no-ops
        have h2 : Memory.findBlock? m2.blocks id = none := by
          rw [← hres]; exact h1
        simp [Memory.writeByte, Memory.getBlock?, h1, h2]
    | some b =>
        -- both runs write the shared block through the same gate
        have h2 : Memory.getBlock? m2 id = some b := by
          show Memory.findBlock? m2.blocks id = some b
          rw [← hres]; exact h1
        have h1' : Memory.getBlock? m1 id = some b := h1
        by_cases hgate : (b.isAllocated && b.canWrite && off < b.size) = true
        · rw [getBlock?_writeByte_eq m1 id off byte b h1' hgate,
              getBlock?_writeByte_eq m2 id off byte b h2 hgate]
        · -- the gate fails on the shared block: both writes are no-ops
          have h2' : Memory.findBlock? m2.blocks id = some b := h2
          unfold Memory.writeByte Memory.getBlock?
          rw [h1, h2']
          dsimp only
          split
          · rename_i hg
            exact absurd hg hgate
          · exact hres
  · -- the written id is not the query: the query's lookup is untouched
    have hne : id ≠ id' := by
      intro hcon; rw [hcon] at hpid; simp at hpid
    rw [getBlock?_writeByte_ne m1 id id' off byte hne,
        getBlock?_writeByte_ne m2 id id' off byte hne]
    exact hfind id' hid'

/-! ## The two-axis theorem (the ref-free fragment) -/

/-- **The two-axis theorem, the ref-free fragment.** Two runs of the
store-threaded evaluator from contexts agreeing on the attacker-visible
bindings (the value axis) and arbitrary stores return the same value
with each store threaded unchanged — so any state-axis agreement the
stores had survives trivially. The value axis is `eval_low_agree` over
the first-order fragment (the closure-soundness boundary), the state
axis is the frame lemma's store-threading. -/
theorem evalStore_two_axis (fuel : Nat)
    (l : String → Morph.Specs.TaintFlow.Label)
    (ctx1 ctx2 : Morph.Executable.Context) (hlow : CtxAgreeLow l ctx1 ctx2)
    (m1 m2 : Memory) (e : Morph.Syntax.Expr)
    (hfo : FirstOrder e) (hnr : hasRef e = false)
    (hrefs : ∀ n ∈ fvars e, Morph.Specs.TaintFlow.Label.le (l n)
      Morph.Specs.TaintFlow.Label.pub)
    (v : Morph.Syntax.Expr) (hval : evalWithFuel fuel ctx1 e = some v) :
    evalStore fuel m1 ctx1 e = some (v, m1) ∧
    evalStore fuel m2 ctx2 e = some (v, m2) := by
  constructor
  · rw [evalStore_frame fuel m1 ctx1 e hnr, hval]
    rfl
  · rw [evalStore_frame fuel m2 ctx2 e hnr,
      ← eval_low_agree l fuel hlow e hfo hrefs, hval]
    rfl

end Morph.Proofs.Memory.Agree
