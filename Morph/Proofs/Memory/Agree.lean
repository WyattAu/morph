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

/-! ## The two-axis theorem over the store fragment -/

/-- The reads agree on equal blocks: readByte is a function of the
block alone. -/
theorem readByte_eq_of_blockEq {m1 m2 : Memory} {id : Core.BlockId}
    {off : Nat} (h : m1.getBlock? id = m2.getBlock? id) :
    m1.readByte id off = m2.readByte id off := by
  unfold Memory.readByte
  rw [h]

/-- The cast agrees: the same operand value means the same location and
hence the same rights-test and the same narrowing. -/
theorem castAt_agree (m1 m2 : Memory)
    (hmem : MemAgree (fun _ => true) m1 m2)
    (av : Syntax.Expr) (cap : Core.Capability)
    (v1 v2 : Syntax.Expr) (m1' m2' : Memory)
    (h1 : castAt av m1 cap = some (v1, m1'))
    (h2 : castAt av m2 cap = some (v2, m2')) :
    v1 = v2 ∧ MemAgree (fun _ => true) m1' m2' := by
  obtain ⟨hctr, hfind⟩ := hmem
  unfold castAt at h1 h2
  cases av with
  | lit l =>
      cases l with
      | loc id =>
          simp at h1 h2
          have hlook : m1.getBlock? ⟨id⟩ = m2.getBlock? ⟨id⟩ := hfind ⟨id⟩ rfl
          rw [← hlook] at h2
          cases hmb : m1.getBlock? ⟨id⟩ with
          | none =>
              rw [hmb] at h1 h2
              simp at h1 h2
          | some b =>
              rw [hmb] at h1 h2
              dsimp only at h1 h2
              cases hg : b.rights.contains cap with
              | false =>
                  rw [hg] at h1 h2
                  simp at h1 h2
              | true =>
                  rw [hg] at h1 h2
                  simp at h1 h2
                  obtain ⟨rfl, rfl⟩ := h1
                  obtain ⟨rfl, rfl⟩ := h2
                  refine ⟨rfl, ⟨hctr, ?_⟩⟩
                  intro id' _
                  simp only [Memory.getBlock?]
                  have hmb2 : m2.getBlock? ⟨id⟩ = some b := by
                    rw [← hlook]; exact hmb
                  by_cases hI : (⟨id⟩ : Core.BlockId) = id'
                  · subst hI
                    rw [findBlock?_updateBlock_self m1.blocks ⟨id⟩
                        ({ b with rights := [cap] } : Block) ⟨b, hmb⟩,
                        findBlock?_updateBlock_self m2.blocks ⟨id⟩
                        ({ b with rights := [cap] } : Block) ⟨b, hmb2⟩]
                  · rw [findBlock?_updateBlock_ne m1.blocks ⟨id⟩ id'
                        ({ b with rights := [cap] } : Block) (by simpa using hI),
                        findBlock?_updateBlock_ne m2.blocks ⟨id⟩ id'
                        ({ b with rights := [cap] } : Block) (by simpa using hI)]
                    exact hfind id' rfl
      | _ =>
          simp at h1 h2
          obtain ⟨rfl, rfl⟩ := h1
          obtain ⟨rfl, rfl⟩ := h2
          exact ⟨rfl, ⟨hctr, hfind⟩⟩
  | _ =>
      simp at h1 h2
      obtain ⟨rfl, rfl⟩ := h1
      obtain ⟨rfl, rfl⟩ := h2
      exact ⟨rfl, ⟨hctr, hfind⟩⟩

/-- The catch-all arms' agreement: the pure evaluator decides the value
(`eval_low_agree`), the store threads unchanged (the frame's shape). -/
theorem evalWithFuel_map_agree
    (l : String → Morph.Specs.TaintFlow.Label)
    (ctx1 ctx2 : Morph.Executable.Context) (hlow : CtxAgreeLow l ctx1 ctx2)
    {e : Syntax.Expr} (hfo : FirstOrder e)
    (hrefs : ∀ n ∈ fvars e, Morph.Specs.TaintFlow.Label.le (l n)
      Morph.Specs.TaintFlow.Label.pub)
    (m1 m2 : Memory) (hmem : MemAgree (fun _ => true) m1 m2)
    (v1 v2 : Syntax.Expr) (m1' m2' : Memory)
    (h1 : (evalWithFuel (fuel + 1) ctx1 e).map (fun x => (x, m1)) = some (v1, m1'))
    (h2 : (evalWithFuel (fuel + 1) ctx2 e).map (fun x => (x, m2)) = some (v2, m2')) :
    v1 = v2 ∧ MemAgree (fun _ => true) m1' m2' := by
  cases hw1 : evalWithFuel (fuel + 1) ctx1 e with
  | none => rw [hw1] at h1; simp at h1
  | some w1 =>
      rw [hw1] at h1
      rw [← eval_low_agree l (fuel + 1) hlow e hfo hrefs, hw1] at h2
      have h1' : Option.map (fun x => (x, m1)) (some w1) = some (v1, m1') := h1
      have h2' : Option.map (fun x => (x, m2)) (some w1) = some (v2, m2') := h2
      simp only [Option.map_some] at h1' h2'
      simp at h1' h2'
      obtain ⟨rfl, rfl⟩ := h1'
      obtain ⟨rfl, rfl⟩ := h2'
      exact ⟨rfl, hmem⟩

/-- **The two-axis theorem over the store fragment (the full-agreement
base).** Two runs of the store-threaded evaluator from contexts agreeing
on the attacker-visible bindings (the secret bindings may differ but
are never read — the `hrefs` premise), stores agreeing on every block
and the id counters (`MemAgree` under the trivial policy), return the
same value and leave the stores in the agreement. `FirstOrder` already
covers the five ref arms; each arm is carried by the authority lemmas
(allocate/free/writeByte preserve `MemAgree`, the reads and the cast
agree on equal blocks); every other arm is the frame-shaped catch-all,
carried by `eval_low_agree` plus the store-threading. The
general-policy version (the attacker-visible blocks only, the minted
ids tracked so their fresh blocks stay identical) is the recorded next
slice. -/
/-- The size form of the low-agreement theorem: the induction is on the
expression's size with the fuel quantified inside, so the block arm's
tail recursion (at `fuel + 1`, over a smaller expression) is in the IH's
scope — the fuel induction could not give that. -/
theorem evalStore_low_agree_size (n : Nat)
    (l : String → Morph.Specs.TaintFlow.Label) :
    ∀ (ctx1 ctx2 : Morph.Executable.Context), CtxAgreeLow l ctx1 ctx2 →
      ∀ (fuel : Nat) (e : Syntax.Expr), sizeOf e < n → FirstOrder e →
      (∀ n ∈ fvars e, Morph.Specs.TaintFlow.Label.le (l n)
        Morph.Specs.TaintFlow.Label.pub) →
      ∀ (m1 m2 : Memory), MemAgree (fun _ => true) m1 m2 →
        ∀ v1 v2 : Syntax.Expr, ∀ m1' m2' : Memory,
          evalStore fuel m1 ctx1 e = some (v1, m1') →
          evalStore fuel m2 ctx2 e = some (v2, m2') →
          v1 = v2 ∧ MemAgree (fun _ => true) m1' m2' := by
  induction n with
  | zero =>
      intro ctx1 ctx2 hlow fuel e hn hfo hrefs m1 m2 hmem v1 v2 m1' m2' h1 h2
      omega
  | succ n ih =>
      intro ctx1 ctx2 hlow fuel e hn hfo hrefs m1 m2 hmem v1 v2 m1' m2' h1 h2
      rcases fuel with _ | fuel
      · simp [evalStore] at h1
      cases e with
      | bvar n =>
          simp only [evalStore] at h1 h2
          have hbv : Morph.Executable.Context.getBv? ctx1 n
              = Morph.Executable.Context.getBv? ctx2 n :=
            congrArg
              (fun bvs => (⟨bvs, ctx1.fvs⟩ : Morph.Executable.Context).getBv? n)
              hlow.1
          rw [hbv] at h1
          cases hw : Morph.Executable.Context.getBv? ctx2 n with
          | none => rw [hw] at h1 h2; simp at h1 h2
          | some w =>
              rw [hw] at h1 h2
              simp only [Option.map_some] at h1 h2
              obtain ⟨rfl, rfl⟩ := h1
              obtain ⟨rfl, rfl⟩ := h2
              exact ⟨rfl, hmem⟩
      | fvar name =>
          simp only [evalStore] at h1 h2
          have hfv : ctx1.getFv? name = ctx2.getFv? name :=
            hlow.2 name (hrefs name (by simp [fvars]))
          rw [hfv] at h1
          cases hw : ctx2.getFv? name with
          | none => rw [hw] at h1 h2; simp at h1 h2
          | some w =>
              rw [hw] at h1 h2
              simp only [Option.map_some] at h1 h2
              obtain ⟨rfl, rfl⟩ := h1
              obtain ⟨rfl, rfl⟩ := h2
              exact ⟨rfl, hmem⟩
      | lit v =>
          simp only [evalStore] at h1 h2
          simp at h1 h2
          obtain ⟨rfl, rfl⟩ := h1
          obtain ⟨rfl, rfl⟩ := h2
          exact ⟨rfl, hmem⟩
      | none_ =>
          simp only [evalStore] at h1 h2
          simp at h1 h2
          obtain ⟨rfl, rfl⟩ := h1
          obtain ⟨rfl, rfl⟩ := h2
          exact ⟨rfl, hmem⟩
      | lam n body => cases hfo
      | refCreate a cap t =>
          cases hfo with
          | refCreate _ _ _ hsub =>
              have hEq : sizeOf (Expr.refCreate a cap t)
                  = 1 + sizeOf a + sizeOf cap + sizeOf t := by simp
              simp only [evalStore] at h1 h2
              cases hsub1 : evalStore fuel m1 ctx1 a with
              | none => rw [hsub1] at h1; simp at h1
              | some p1 =>
                  obtain ⟨av1, nm1⟩ := p1
                  rw [hsub1] at h1
                  simp only [Bind.bind, Option.bind_some] at h1
                  cases hsub2 : evalStore fuel m2 ctx2 a with
                  | none => rw [hsub2] at h2; simp at h2
                  | some p2 =>
                      obtain ⟨av2, nm2⟩ := p2
                      rw [hsub2] at h2
                      simp only [Bind.bind, Option.bind_some] at h2
                      obtain ⟨hav, hmagree⟩ :=
                        ih l ctx1 ctx2 hlow fuel a (by omega) hsub
                          (fun n hn => hrefs n (by
                            simp only [fvars]; exact hn))
                          m1 m2 hmem av1 av2 nm1 nm2 hsub1 hsub2
                      rw [← hav] at h2
                      cases av1 with
                      | lit lv =>
                          dsimp only at h1 h2
                          simp only [Option.some_inj, Prod.mk.injEq] at h1 h2
                          obtain ⟨rfl, rfl⟩ := h1
                          obtain ⟨rfl, rfl⟩ := h2
                          obtain ⟨hmem2, hid⟩ :=
                            MemAgree_allocate (fun _ => true) nm1 nm2
                              (Morph.Memory.layoutOf t).1 1 hmagree
                          refine ⟨?_, hmem2⟩
                          exact congrArg
                            (fun bid => Syntax.Expr.lit (Core.Value.loc bid.id)) hid
                      | _ => simp at h1 h2
      | refLoad a =>
          cases hfo with
          | refLoad _ hsub =>
              have hEq : sizeOf (Expr.refLoad a) = 1 + sizeOf a := by simp
              simp only [evalStore] at h1 h2
              cases hsub1 : evalStore fuel m1 ctx1 a with
              | none => rw [hsub1] at h1; simp at h1
              | some p1 =>
                  obtain ⟨av1, nm1⟩ := p1
                  rw [hsub1] at h1
                  simp only [Bind.bind, Option.bind_some] at h1
                  cases hsub2 : evalStore fuel m2 ctx2 a with
                  | none => rw [hsub2] at h2; simp at h2
                  | some p2 =>
                      obtain ⟨av2, nm2⟩ := p2
                      rw [hsub2] at h2
                      simp only [Bind.bind, Option.bind_some] at h2
                      obtain ⟨hav, hmagree⟩ :=
                        ih l ctx1 ctx2 hlow fuel a (by omega) hsub
                          (fun n hn => hrefs n (by
                            simp only [fvars]; exact hn))
                          m1 m2 hmem av1 av2 nm1 nm2 hsub1 hsub2
                      rw [← hav] at h2
                      cases av1 with
                      | lit l =>
                          cases l with
                          | loc id =>
                              dsimp only at h1 h2
                              have hread : nm1.readByte ⟨id⟩ 0
                                  = nm2.readByte ⟨id⟩ 0 :=
                                readByte_eq_of_blockEq (hmagree.2 ⟨id⟩ rfl)
                              rw [hread] at h1
                              cases hr : nm2.readByte ⟨id⟩ 0 with
                              | none => rw [hr] at h1 h2; simp at h1 h2
                              | some b =>
                                  rw [hr] at h1 h2
                                  simp at h1 h2
                                  obtain ⟨rfl, rfl⟩ := h1
                                  obtain ⟨rfl, rfl⟩ := h2
                                  exact ⟨rfl, hmagree⟩
                          | _ => simp at h1 h2
                      | _ => simp at h1 h2
      | refStore a v t =>
          cases hfo with
          | refStore _ _ _ hsuba hsubv =>
              have hEq : sizeOf (Expr.refStore a v t)
                  = 1 + sizeOf a + sizeOf v + sizeOf t := by simp
              simp only [evalStore] at h1 h2
              cases hsub1 : evalStore fuel m1 ctx1 a with
              | none => rw [hsub1] at h1; simp at h1
              | some p1 =>
                  obtain ⟨av1, nm1⟩ := p1
                  rw [hsub1] at h1
                  simp only [Bind.bind, Option.bind_some] at h1
                  cases hsub2 : evalStore fuel m2 ctx2 a with
                  | none => rw [hsub2] at h2; simp at h2
                  | some p2 =>
                      obtain ⟨av2, nm2⟩ := p2
                      rw [hsub2] at h2
                      simp only [Bind.bind, Option.bind_some] at h2
                      obtain ⟨hav, hmagree⟩ :=
                        ih l ctx1 ctx2 hlow fuel a (by omega) hsuba
                          (fun n hn => hrefs n (by
                            simp only [fvars]; exact List.mem_append.mpr (Or.inl hn)))
                          m1 m2 hmem av1 av2 nm1 nm2 hsub1 hsub2
                      rw [← hav] at h2
                      cases av1 with
                      | lit l =>
                          cases l with
                          | loc id =>
                              try dsimp only at h1 h2
                              cases hsub3 : evalStore fuel nm1 ctx1 v with
                              | none => rw [hsub3] at h1; simp at h1
                              | some p3 =>
                                  obtain ⟨vv1, nm3⟩ := p3
                                  rw [hsub3] at h1
                                  simp only [Bind.bind, Option.bind_some] at h1
                                  cases hsub4 : evalStore fuel nm2 ctx2 v with
                                  | none => rw [hsub4] at h2; simp at h2
                                  | some p4 =>
                                      obtain ⟨vv2, nm4⟩ := p4
                                      rw [hsub4] at h2
                                      simp only [Bind.bind, Option.bind_some] at h2
                                      obtain ⟨hvv, hmagree2⟩ :=
                                        ih l ctx1 ctx2 hlow fuel v (by omega) hsubv
                                          (fun n hn => hrefs n (by
                                            simp only [fvars]; exact List.mem_append.mpr (Or.inr hn)))
                                          nm1 nm2 hmagree vv1 vv2 nm3 nm4 hsub3 hsub4
                                      rw [← hvv] at h2
                                      cases vv1 with
                                      | lit w =>
                                          dsimp only at h1 h2
                                          obtain ⟨rfl, rfl⟩ := h1
                                          obtain ⟨rfl, rfl⟩ := h2
                                          exact ⟨rfl,
                                            MemAgree_writeByte (fun _ => true) nm3 nm4
                                              ⟨id⟩ 0 (valueToByte w) hmagree2⟩
                                      | _ => simp at h1 h2
                          | _ => simp at h1 h2
                      | _ => simp at h1 h2
      | refFree a =>
          cases hfo with
          | refFree _ hsub =>
              have hEq : sizeOf (Expr.refFree a) = 1 + sizeOf a := by simp
              simp only [evalStore] at h1 h2
              cases hsub1 : evalStore fuel m1 ctx1 a with
              | none => rw [hsub1] at h1; simp at h1
              | some p1 =>
                  obtain ⟨av1, nm1⟩ := p1
                  rw [hsub1] at h1
                  simp only [Bind.bind, Option.bind_some] at h1
                  cases hsub2 : evalStore fuel m2 ctx2 a with
                  | none => rw [hsub2] at h2; simp at h2
                  | some p2 =>
                      obtain ⟨av2, nm2⟩ := p2
                      rw [hsub2] at h2
                      simp only [Bind.bind, Option.bind_some] at h2
                      obtain ⟨hav, hmagree⟩ :=
                        ih l ctx1 ctx2 hlow fuel a (by omega) hsub
                          (fun n hn => hrefs n (by
                            simp only [fvars]; exact hn))
                          m1 m2 hmem av1 av2 nm1 nm2 hsub1 hsub2
                      rw [← hav] at h2
                      cases av1 with
                      | lit l =>
                          cases l with
                          | loc id =>
                              dsimp only at h1 h2
                              obtain ⟨rfl, rfl⟩ := h1
                              obtain ⟨rfl, rfl⟩ := h2
                              exact ⟨rfl,
                                MemAgree_free (fun _ => true) nm1 nm2 ⟨id⟩ hmagree⟩
                          | _ => simp at h1 h2
                      | _ => simp at h1 h2
      | refCast a cap =>
          cases hfo with
          | refCast _ _ hsub =>
              have hEq : sizeOf (Expr.refCast a cap) = 1 + sizeOf a + sizeOf cap := by simp
              simp only [evalStore] at h1 h2
              cases hsub1 : evalStore fuel m1 ctx1 a with
              | none => rw [hsub1] at h1; simp at h1
              | some p1 =>
                  obtain ⟨av1, nm1⟩ := p1
                  rw [hsub1] at h1
                  simp only [Bind.bind, Option.bind_some] at h1
                  cases hsub2 : evalStore fuel m2 ctx2 a with
                  | none => rw [hsub2] at h2; simp at h2
                  | some p2 =>
                      obtain ⟨av2, nm2⟩ := p2
                      rw [hsub2] at h2
                      simp only [Bind.bind, Option.bind_some] at h2
                      obtain ⟨hav, hmagree⟩ :=
                        ih l ctx1 ctx2 hlow fuel a (by omega) hsub
                          (fun n hn => hrefs n (by
                            simp only [fvars]; exact hn))
                          m1 m2 hmem av1 av2 nm1 nm2 hsub1 hsub2
                      rw [← hav] at h2
                      exact castAt_agree nm1 nm2 hmagree av1 cap v1 v2 m1' m2' h1 h2
      | let_ a b =>
          cases hfo with
          | let_ _ _ hsubA hsubB =>
              have hEq : sizeOf (Expr.let_ a b) = 1 + sizeOf a + sizeOf b := by simp
              simp only [evalStore] at h1 h2
              cases hsub1 : evalStore fuel m1 ctx1 a with
              | none => rw [hsub1] at h1; simp at h1
              | some p1 =>
                  obtain ⟨av1, nm1⟩ := p1
                  rw [hsub1] at h1
                  simp only [Bind.bind, Option.bind_some] at h1
                  cases hsub2 : evalStore fuel m2 ctx2 a with
                  | none => rw [hsub2] at h2; simp at h2
                  | some p2 =>
                      obtain ⟨av2, nm2⟩ := p2
                      rw [hsub2] at h2
                      simp only [Bind.bind, Option.bind_some] at h2
                      obtain ⟨hav, hmagree⟩ :=
                        ih l ctx1 ctx2 hlow fuel a (by omega) hsubA
                          (fun n hn => hrefs n (by
                            simp only [fvars]; exact List.mem_append.mpr (Or.inl hn)))
                          m1 m2 hmem av1 av2 nm1 nm2 hsub1 hsub2
                      rw [← hav] at h2
                      have hlow2 : CtxAgreeLow l (ctx1.pushBv av1) (ctx2.pushBv av1) :=
                        CtxAgreeLow_pushBv hlow av1
                      exact ih l _ _ hlow2 fuel b (by omega) hsubB
                        (fun n hn => hrefs n (by
                          simp only [fvars]; exact List.mem_append.mpr (Or.inr hn)))
                        nm1 nm2 hmagree v1 v2 m1' m2' h1 h2
      | ifThenElse c t f =>
          cases hfo with
          | ifThenElse _ _ _ hsubC hsubT hsubF =>
              have hEq : sizeOf (Expr.ifThenElse c t f)
                  = 1 + sizeOf c + sizeOf t + sizeOf f := by simp
              simp only [evalStore] at h1 h2
              cases hsub1 : evalStore fuel m1 ctx1 c with
              | none => rw [hsub1] at h1; simp at h1
              | some p1 =>
                  obtain ⟨cv1, nm1⟩ := p1
                  rw [hsub1] at h1
                  simp only [Bind.bind, Option.bind_some] at h1
                  cases hsub2 : evalStore fuel m2 ctx2 c with
                  | none => rw [hsub2] at h2; simp at h2
                  | some p2 =>
                      obtain ⟨cv2, nm2⟩ := p2
                      rw [hsub2] at h2
                      simp only [Bind.bind, Option.bind_some] at h2
                      obtain ⟨hav, hmagree⟩ :=
                        ih l ctx1 ctx2 hlow fuel c (by omega) hsubC
                          (fun n hn => hrefs n (by
                            simp only [fvars]
                            exact List.mem_append.mpr
                              (Or.inl (List.mem_append.mpr (Or.inl hn)))))
                          m1 m2 hmem cv1 cv2 nm1 nm2 hsub1 hsub2
                      rw [← hav] at h2
                      cases cv1 with
                      | lit v =>
                          cases v with
                          | bool bl =>
                              cases bl
                              · exact ih l ctx1 ctx2 hlow fuel f (by omega) hsubF
                                  (fun n hn => hrefs n (by
                                    simp only [fvars]
                                    exact List.mem_append.mpr (Or.inr hn)))
                                  nm1 nm2 hmagree v1 v2 m1' m2' h1 h2
                              · exact ih l ctx1 ctx2 hlow fuel t (by omega) hsubT
                                  (fun n hn => hrefs n (by
                                    simp only [fvars]
                                    exact List.mem_append.mpr
                                      (Or.inl (List.mem_append.mpr (Or.inr hn)))))
                                  nm1 nm2 hmagree v1 v2 m1' m2' h1 h2
                          | _ => simp at h1 h2
                      | _ => simp at h1 h2
      | block es =>
          obtain ⟨hfoall⟩ := hfo
          have hEqB : sizeOf (Expr.block es) = 1 + sizeOf es := by simp
          have hszE : sizeOf es < n := by omega
          cases es with
          | nil =>
              simp only [evalStore] at h1 h2
              obtain ⟨rfl, rfl⟩ := h1
              obtain ⟨rfl, rfl⟩ := h2
              exact ⟨rfl, hmem⟩
          | cons e' es' =>
              have hEqC : sizeOf (e' :: es') = 1 + sizeOf e' + sizeOf es' := by simp
              have hEqB2 : sizeOf (Expr.block es') = 1 + sizeOf es' := by simp
              have hfo1 : FirstOrder e' := hfoall e' (by simp)
              have hfo2 : ∀ x ∈ es', FirstOrder x :=
                fun x hx => hfoall x (List.mem_cons_of_mem _ hx)
              have he'1 : sizeOf e' < n := by omega
              have hszT : sizeOf (Expr.block es') < n := by omega
              have hpub1 : ∀ n' ∈ fvars e', Morph.Specs.TaintFlow.Label.le (l n')
                  Morph.Specs.TaintFlow.Label.pub :=
                fun n' hn' => hrefs n' (by simpa [fvars, fvarsList] using hn')
              have hpubT : ∀ n' ∈ fvars (Expr.block es'),
                  Morph.Specs.TaintFlow.Label.le (l n')
                  Morph.Specs.TaintFlow.Label.pub :=
                fun n' hn' => hrefs n' (by
                  simpa [fvars, fvarsList] using
                    List.mem_append.mpr (Or.inr (List.mem_append.mpr (Or.inl hn'))))
              cases es' with
              | nil =>
                  -- the singleton block: the element decides, store threaded
                  simp only [evalStore] at h1 h2
                  exact ih l ctx1 ctx2 hlow fuel e' (by omega) hfo1 hpub1
                    m1 m2 hmem v1 v2 m1' m2' h1 h2
              | cons e'' es'' =>
                  -- the ≥2 block: the head is discarded (its agreement still
                  -- yields the store agreement), the tail block recursed at
                  -- `fuel + 1` over a smaller expression
                  simp only [evalStore] at h1 h2
                  cases hsub1 : evalStore fuel m1 ctx1 e' with
                  | none => rw [hsub1] at h1; simp at h1
                  | some p1 =>
                      obtain ⟨av1, nm1⟩ := p1
                      rw [hsub1] at h1
                      simp only [Bind.bind, Option.bind_some] at h1
                      dsimp only at h1
                      cases hsub2 : evalStore fuel m2 ctx2 e' with
                      | none => rw [hsub2] at h2; simp at h2
                      | some p2 =>
                          obtain ⟨av2, nm2⟩ := p2
                          rw [hsub2] at h2
                          simp only [Bind.bind, Option.bind_some] at h2
                          dsimp only at h2
                          obtain ⟨_, hmagree⟩ :=
                            ih l ctx1 ctx2 hlow fuel e' (by omega) hfo1 hpub1
                              m1 m2 hmem av1 av2 nm1 nm2 hsub1 hsub2
                          obtain ⟨hval, hmagree2⟩ :=
                            ih l ctx1 ctx2 hlow (fuel + 1) (Expr.block es') (by omega)
                              (FirstOrder.block es' hfo2) hpubT
                              nm1 nm2 hmagree v1 v2 m1' m2' h1 h2
                          exact ⟨hval, hmagree2⟩
      | _ =>
          -- the frame-shaped catch-all: the pure evaluator decides, the
          -- store threads unchanged
          simp only [evalStore] at h1 h2
          exact evalWithFuel_map_agree l ctx1 ctx2 hlow hfo hrefs
            m1 m2 hmem v1 v2 m1' m2' h1 h2

/-- The low-agreement theorem at its original (fuel-outer) signature —
the size form's corollary. Every downstream consumer keeps its scope. -/
theorem evalStore_low_agree_full (fuel : Nat)
    (l : String → Morph.Specs.TaintFlow.Label)
    (ctx1 ctx2 : Morph.Executable.Context) (hlow : CtxAgreeLow l ctx1 ctx2) :
    ∀ (e : Syntax.Expr), FirstOrder e →
      (∀ n ∈ fvars e, Morph.Specs.TaintFlow.Label.le (l n)
        Morph.Specs.TaintFlow.Label.pub) →
      ∀ (m1 m2 : Memory), MemAgree (fun _ => true) m1 m2 →
        ∀ v1 v2 : Syntax.Expr, ∀ m1' m2' : Memory,
          evalStore fuel m1 ctx1 e = some (v1, m1') →
          evalStore fuel m2 ctx2 e = some (v2, m2') →
          v1 = v2 ∧ MemAgree (fun _ => true) m1' m2' :=
  fun e hfo hrefs m1 m2 hmem v1 v2 m1' m2' h1 h2 =>
    evalStore_low_agree_size (sizeOf e + 1) l ctx1 ctx2 hlow fuel e
      (Nat.lt_succ_self _) hfo hrefs m1 m2 hmem v1 v2 m1' m2' h1 h2

/-! ## The general-policy form (split by the initial counter) -/

/-- The state-axis agreement for an arbitrary policy, split by the
initial counter `n0`: ids below it agree only where `P` classifies them
(the attacker-visible blocks; hidden ones may differ); ids at or above
it agree always — they are exactly the ids minted during the run
(counters start at `n0` and never shrink), whose blocks are created
identically in lockstep. No minted-list threading is needed: the zone is
a constant parameter. -/
def MemAgreeFrom (n0 : Nat) (P : Core.BlockId → Bool) (m1 m2 : Memory) : Prop :=
  n0 ≤ m1.nextBlockId ∧
  m1.nextBlockId = m2.nextBlockId ∧
  ∀ id, (id.id < n0 ∧ P id = true) ∨ n0 ≤ id.id →
    Memory.getBlock? m1 id = Memory.getBlock? m2 id

/-- The trivial-policy instance recovers the full agreement. -/
theorem memAgreeFrom_top {n0 : Nat} {m1 m2 : Memory}
    (h : MemAgreeFrom n0 (fun _ => true) m1 m2) :
    MemAgree (fun _ => true) m1 m2 := by
  obtain ⟨-, hctr, hfind⟩ := h
  refine ⟨hctr, fun id _ => hfind id ?_⟩
  rcases Nat.lt_or_ge id.id n0 with hlt | hge
  · exact Or.inl ⟨hlt, rfl⟩
  · exact Or.inr hge

/-- Allocation stays in lockstep: the fresh id is at or above `n0` (the
counter never shrinks), the fresh blocks are identical, and every other
id's lookup falls through to the tails. -/
theorem MemAgreeFrom_allocate (n0 : Nat) (P : Core.BlockId → Bool)
    (m1 m2 : Memory) (size alignment : Nat) (h : MemAgreeFrom n0 P m1 m2) :
    MemAgreeFrom n0 P (m1.allocate size alignment).1 (m2.allocate size alignment).1 := by
  obtain ⟨hle, hctr, hfind⟩ := h
  refine ⟨Nat.le_trans hle (Nat.le_succ _), ?_, ?_⟩
  · show m1.nextBlockId + 1 = m2.nextBlockId + 1
    rw [hctr]
  · intro id hz
    simp only [Memory.allocate, Memory.getBlock?]
    rw [hctr]
    by_cases hmatch : (({ id := m2.nextBlockId } : Core.BlockId) == id) = true
    · rw [findBlock?_cons_self id (eq_of_beq hmatch),
        findBlock?_cons_self id (eq_of_beq hmatch)]
    · have hne : ({ id := m2.nextBlockId } : Core.BlockId) ≠ id := by
        simpa using hmatch
      rw [findBlock?_cons_ne hne, findBlock?_cons_ne hne]
      exact hfind id hz

/-- Freeing preserves the agreement: for a zone id the runs hold the same
block (or neither holds one) and scrub identically; an out-of-zone id's
update leaves every zone lookup untouched. -/
theorem MemAgreeFrom_free (n0 : Nat) (P : Core.BlockId → Bool)
    (m1 m2 : Memory) (id : Core.BlockId) (h : MemAgreeFrom n0 P m1 m2) :
    MemAgreeFrom n0 P (m1.free id) (m2.free id) := by
  obtain ⟨hle, hctr, hfind⟩ := h
  refine ⟨by rw [free_nextBlockId]; exact hle,
    by rw [free_nextBlockId, free_nextBlockId]; exact hctr, ?_⟩
  intro id' hz
  by_cases hpid : (id == id') = true
  · have hieq : id = id' := eq_of_beq hpid
    subst hieq
    have hres : Memory.findBlock? m1.blocks id = Memory.findBlock? m2.blocks id :=
      hfind id hz
    cases h1 : Memory.findBlock? m1.blocks id with
    | none =>
        have h2 : Memory.findBlock? m2.blocks id = none := by
          rw [← hres]; exact h1
        simp [Memory.free, Memory.getBlock?, h1, h2]
    | some b =>
        have h2 : Memory.getBlock? m2 id = some b := by
          show Memory.findBlock? m2.blocks id = some b
          rw [← hres]; exact h1
        have h1' : Memory.getBlock? m1 id = some b := h1
        rw [getBlock?_free_eq m1 id b h1', getBlock?_free_eq m2 id b h2]
  · have hne : id ≠ id' := by
      intro hcon; rw [hcon] at hpid; simp at hpid
    rw [getBlock?_free_ne m1 id id' hne, getBlock?_free_ne m2 id id' hne]
    exact hfind id' hz

/-- Writing preserves the agreement: for a zone id the shared block makes
the gate decide identically and the write lands identical bytes; an
out-of-zone id's update leaves every zone lookup untouched. -/
theorem MemAgreeFrom_writeByte (n0 : Nat) (P : Core.BlockId → Bool)
    (m1 m2 : Memory) (id : Core.BlockId) (off : Nat) (byte : MemByte)
    (h : MemAgreeFrom n0 P m1 m2) :
    MemAgreeFrom n0 P (m1.writeByte id off byte) (m2.writeByte id off byte) := by
  obtain ⟨hle, hctr, hfind⟩ := h
  refine ⟨by rw [writeByte_nextBlockId]; exact hle,
    by rw [writeByte_nextBlockId, writeByte_nextBlockId]; exact hctr, ?_⟩
  intro id' hz
  by_cases hpid : (id == id') = true
  · have hieq : id = id' := eq_of_beq hpid
    subst hieq
    have hres : Memory.findBlock? m1.blocks id = Memory.findBlock? m2.blocks id :=
      hfind id hz
    cases h1 : Memory.findBlock? m1.blocks id with
    | none =>
        have h2 : Memory.findBlock? m2.blocks id = none := by
          rw [← hres]; exact h1
        simp [Memory.writeByte, Memory.getBlock?, h1, h2]
    | some b =>
        have h2 : Memory.getBlock? m2 id = some b := by
          show Memory.findBlock? m2.blocks id = some b
          rw [← hres]; exact h1
        have h1' : Memory.getBlock? m1 id = some b := h1
        by_cases hgate : (b.isAllocated && b.canWrite && off < b.size) = true
        · rw [getBlock?_writeByte_eq m1 id off byte b h1' hgate,
              getBlock?_writeByte_eq m2 id off byte b h2 hgate]
        · have h2' : Memory.findBlock? m2.blocks id = some b := h2
          unfold Memory.writeByte Memory.getBlock?
          rw [h1, h2']
          dsimp only
          split
          · rename_i hg
            exact absurd hg hgate
          · exact hres
  · have hne : id ≠ id' := by
      intro hcon; rw [hcon] at hpid; simp at hpid
    rw [getBlock?_writeByte_ne m1 id id' off byte hne,
        getBlock?_writeByte_ne m2 id id' off byte hne]
    exact hfind id' hz

/-- A zone id's read agrees across the agreeing stores. -/
theorem MemAgreeFrom_readByte (n0 : Nat) (P : Core.BlockId → Bool)
    (m1 m2 : Memory) (id : Core.BlockId) (off : Nat)
    (h : MemAgreeFrom n0 P m1 m2)
    (hz : (id.id < n0 ∧ P id = true) ∨ n0 ≤ id.id) :
    m1.readByte id off = m2.readByte id off :=
  readByte_eq_of_blockEq (h.2.2 id hz)

/-! ## The value zone (the general-policy theorem's address discipline) -/

/-- A value is zone-clean: if it is a location, the id is either below
`n0` and policy-classified, or at/above `n0` (minted during the run). The
general-policy theorem needs every location that reaches a ref arm to be
zone-clean; the counterexample pins in `Morph/Tests/StoreEvalExec.lean`
show why a bare `MemAgreeFrom` premise is insufficient (a nested
`refCreate` goes through the placeholder path and yields location 0
regardless of the policy). -/
def ValZone (n0 : Nat) (P : Core.BlockId → Bool) (v: Syntax.Expr) : Prop :=
  ∀ id, v = .lit (.loc id.id) → (id.id < n0 ∧ P id = true) ∨ n0 ≤ id.id

/-- A context is location-clean: every free-variable binding is. -/
def CtxLocOK (n0 : Nat) (P : Core.BlockId → Bool)
    (ctx : Morph.Executable.Context) : Prop :=
  ∀ n v, ctx.getFv? n = some v → ValZone n0 P v

/-- Pushing a bound variable leaves the free-variable view unchanged. -/
theorem getFv?_pushBv (ctx : Morph.Executable.Context) (v : Syntax.Expr)
    (n : String) :
    (ctx.pushBv v).getFv? n = ctx.getFv? n := rfl

/-- Pushing bound variables leaves the free-variable view unchanged. -/
theorem getFv?_pushBvs (ctx : Morph.Executable.Context) (vs : List Syntax.Expr)
    (n : String) :
    (ctx.pushBvs vs).getFv? n = ctx.getFv? n := rfl

theorem CtxLocOK_pushBv {n0 : Nat} {P : Core.BlockId → Bool}
    {ctx : Morph.Executable.Context} {v : Syntax.Expr}
    (h : CtxLocOK n0 P ctx) : CtxLocOK n0 P (ctx.pushBv v) := by
  intro n v' hv
  rw [getFv?_pushBv] at hv
  exact h n v' hv

theorem CtxLocOK_pushBvs {n0 : Nat} {P : Core.BlockId → Bool}
    {ctx : Morph.Executable.Context} {vs : List Syntax.Expr}
    (h : CtxLocOK n0 P ctx) : CtxLocOK n0 P (ctx.pushBvs vs) := by
  intro n v' hv
  rw [getFv?_pushBvs] at hv
  exact h n v' hv

end Morph.Proofs.Memory.Agree
