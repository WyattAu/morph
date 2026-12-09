/- Copyright 2024-2025 The Morph Project Authors
SPDX-License-Identifier: Apache-2.0
-/

import Morph.Runtime
import Morph.Memory

/-!
# The store-aware evaluator (ADR-039's landing head)

ADR-039: `evalWithFuel` stays pure; a store-aware evaluator lives beside
it, bridged by the frame lemma.

* `RefStmts` — the store fragment: the expressions `evalStore` handles
  faithfully (the ref constructors nested over fragment members, the
  pure leaves).
* `hasRef` — does the expression contain a store-touching constructor
  anywhere.
* `evalStore` — the store-threaded evaluator: the five ref arms over
  the authority's accessors (`allocate`, `readByte`, `writeByte`,
  `free`), the pure leaves, and a catch-all delegating to the pure
  evaluator with the store threaded unchanged.
* `evalStore_frame` — **the bridge**: for store-free expressions,
  `evalStore` is the pure evaluator with the store threaded unchanged.
  Every existing theorem keeps its scope by this lemma.

The first slice's store cell is one byte (offset 0 of a freshly allocated
one-byte block): the value encoding is `valueToByte` (the integer's low
byte; booleans 0/1; everything else undefined) and the load decodes the
byte back as an integer. The typed ABI layout is a later slice.
-/

namespace Morph.StoreEval

open Morph.Runtime Morph.Executable Morph.Syntax

mutual
/-- Does the expression contain a store-touching (ref) constructor
anywhere? -/
def hasRef : Expr → Bool
  | .bvar _ => false
  | .fvar _ => false
  | .lit _ => false
  | .unop _ a => hasRef a
  | .binop _ a b => hasRef a || hasRef b
  | .app f args => hasRef f || hasRefList args
  | .lam _ body => hasRef body
  | .let_ a b => hasRef a || hasRef b
  | .ifThenElse c t f => hasRef c || hasRef t || hasRef f
  | .forLoop s e body => hasRef s || hasRef e || hasRefList body
  | .block es => hasRefList es
  | .match_ scrut bs => hasRef scrut || hasRefBranches bs
  | .field_ a _ => hasRef a
  | .pipe a f => hasRef a || hasRef f
  | .typeAsc a _ => hasRef a
  | .none_ => false
  | .some_ a => hasRef a
  | .ok_ a => hasRef a
  | .err_ a => hasRef a
  | .nullCoalesce a b => hasRef a || hasRef b
  | .tuple_ es => hasRefList es
  | .arrayLit es => hasRefList es
  | .arrayIndex a i => hasRef a || hasRef i
  | .refCreate a _ _ => true
  | .refLoad a => true
  | .refStore a v _ => true
  | .refFree a => true
  | .refCast a _ => true
def hasRefList : List Expr → Bool
  | [] => false
  | e :: es => hasRef e || hasRefList es
def hasRefBranches : List (Pattern × Expr) → Bool
  | [] => false
  | (_, b) :: rest => hasRef b || hasRefBranches rest
end

/-- The store fragment: what `evalStore` handles faithfully — the pure
leaves and the ref constructors nested over fragment members. -/
inductive RefStmts : Expr → Prop where
  | bvar (n : Nat) : RefStmts (.bvar n)
  | fvar (name : String) : RefStmts (.fvar name)
  | lit (v : Morph.Core.Value) : RefStmts (.lit v)
  | lam (n : Nat) (body : Expr) : RefStmts (.lam n body)
  | none_ : RefStmts .none_
  | refCreate (a : Expr) (cap : Morph.Core.Capability) (t : Morph.Core.Typ) :
      RefStmts a → RefStmts (.refCreate a cap t)
  | refLoad (a : Expr) : RefStmts a → RefStmts (.refLoad a)
  | refStore (a v : Expr) (t : Morph.Core.Typ) :
      RefStmts a → RefStmts v → RefStmts (.refStore a v t)
  | refFree (a : Expr) : RefStmts a → RefStmts (.refFree a)
  | refCast (a : Expr) (cap : Morph.Core.Capability) :
      RefStmts a → RefStmts (.refCast a cap)

/-- The first slice's value encoding: the integer's low byte, booleans
0/1, everything else undefined. -/
def valueToByte : Morph.Core.Value → MemByte
  | .int n => .value (UInt8.ofNat n.toNat)
  | .bool b => .value (if b then 1 else 0)
  | _ => .undef

/-- The store-threaded evaluator (ADR-039): the ref arms over the
authority's accessors, the pure leaves, and the catch-all delegation. -/
def evalStore : Nat → Memory → Context → Expr →
    Option (Expr × Memory)
  | 0, _, _, _ => none
  | fuel + 1, m, ctx, e =>
    match e with
    | .bvar n => (ctx.getBv? n).map (·, m)
    | .fvar name => (ctx.getFv? name).map (·, m)
    | .lit v => some (.lit v, m)
    | .lam n body => some (.lam n body, m)
    | .none_ => some (.lit .none, m)
    | .refCreate a _cap _t => do
        let (av, m1) ← evalStore fuel m ctx a
        match av with
        | .lit _ =>
            let (m2, id) := m1.allocate 1 1
            some (.lit (.loc id.id), m2)
        | _ => none
    | .refLoad a => do
        let (av, m1) ← evalStore fuel m ctx a
        match av with
        | .lit (.loc id) =>
            match m1.readByte ⟨id⟩ 0 with
            | some b => some (.lit (.int (b.toUInt8.toNat : Int)), m1)
            | none => none
        | _ => none
    | .refStore a v _t => do
        let (av, m1) ← evalStore fuel m ctx a
        let (vv, m2) ← evalStore fuel m1 ctx v
        match av, vv with
        | .lit (.loc id), .lit val =>
            some (.lit .unit, m2.writeByte ⟨id⟩ 0 (valueToByte val))
        | _, _ => none
    | .refFree a => do
        let (av, m1) ← evalStore fuel m ctx a
        match av with
        | .lit (.loc id) => some (.lit .unit, m1.free ⟨id⟩)
        | _ => none
    | .refCast a _cap => do
        let (av, m1) ← evalStore fuel m ctx a
        some (av, m1)
    | _ => (Morph.Executable.evalWithFuel (fuel + 1) ctx e).map (·, m)

/-- **The frame lemma** (ADR-039's bridge): for store-free expressions,
the store-aware evaluator is the pure evaluator with the store threaded
unchanged — every existing theorem keeps its scope. -/
theorem evalStore_frame (fuel : Nat) (m : Memory) (ctx : Context)
    (e : Expr) (h : hasRef e = false) :
    evalStore fuel m ctx e = (Morph.Executable.evalWithFuel fuel ctx e).map (·, m) := by
  cases fuel with
  | zero => rfl
  | succ fuel =>
      cases e <;> simp [hasRef, evalStore, Morph.Executable.evalWithFuel] at *

/-! ## The capability facts (the OCap groundwork) -/

/-- **Creation mints a live location**: any location `refCreate` returns
names a block that exists in the resulting store — authority is only
ever minted, never fabricated. -/
theorem refCreate_loc_live (fuel : Nat) (m : Memory) (ctx : Context)
    (a : Expr) (cap : Morph.Core.Capability) (t : Morph.Core.Typ)
    (v : Expr) (m' : Memory)
    (heval : evalStore (fuel + 1) m ctx (.refCreate a cap t) = some (v, m')) :
    ∀ id, v = .lit (.loc id) → ∃ b, m'.getBlock? ⟨id⟩ = some b := by
  intro id hid
  unfold evalStore at heval
  cases hsub : evalStore fuel m ctx a with
  | none => simp [hsub] at heval
  | some avm1 =>
      obtain ⟨av, m1⟩ := avm1
      cases av with
      | lit val =>
          simp [hsub] at heval
          obtain ⟨hv, hm'⟩ := heval
          -- the fresh id and the allocation's shape (kernel-computed)
          have hbid : (m1.allocate 1 1).2 = ⟨m1.nextBlockId⟩ := rfl
          have hblocks : (m1.allocate 1 1).1.blocks =
              (⟨m1.nextBlockId⟩, Block.make ⟨m1.nextBlockId⟩ 1 1) ::
                m1.blocks := rfl
          have hid'' : v = .lit (.loc m1.nextBlockId) := by
            rw [← hv]
            rfl
          have hid' : id = m1.nextBlockId := by
            rw [hid''] at hid
            injection hid with h3
            injection h3 with h4
            exact h4.symm
          subst hid'
          subst hm'
          refine ⟨Block.make ⟨m1.nextBlockId⟩ 1 1, ?_⟩
          show Memory.findBlock? (m1.allocate 1 1).1.blocks ⟨m1.nextBlockId⟩ =
            some (Block.make ⟨m1.nextBlockId⟩ 1 1)
          rw [hblocks]
          simp [Memory.findBlock?]
      | _ => simp [hsub] at heval

/-- **Casting keeps the location**: `refCast` returns the operand's value
and store verbatim — it re-tags, it never moves. (The attenuation —
narrowing the block's rights — is the next slice; the rights model and its
write authorization are already in place, ADR-042.) -/
theorem refCast_eq (fuel : Nat) (m : Memory) (ctx : Context) (a : Expr)
    (cap : Morph.Core.Capability) (v : Expr) (m' : Memory)
    (heval : evalStore (fuel + 1) m ctx (.refCast a cap) = some (v, m')) :
    evalStore fuel m ctx a = some (v, m') := by
  unfold evalStore at heval
  cases hsub : evalStore fuel m ctx a with
  | none => simp [hsub] at heval
  | some avm1 =>
      obtain ⟨av, m1⟩ := avm1
      simp [hsub] at heval
      obtain ⟨hv, hm'⟩ := heval
      subst hv
      subst hm'
      rfl

/-! ## The liveness invariant (ADR-041's next provable slice) -/

/-- The store's allocation invariant: every block id below the cursor
exists. Preserved by allocation (the fresh head), by freeing and by
writing (the update keeps every id in place). -/
def IdsBelow (m : Memory) : Prop :=
  ∀ id, id < m.nextBlockId → ∃ b, (⟨id⟩, b) ∈ m.blocks

/-- A literal integer is never a location literal. -/
theorem lit_int_ne_loc (n : Int) (id : Nat) :
    Expr.lit (.int n) ≠ Expr.lit (.loc id) := by
  intro h
  injection h with h2
  cases h2

/-- A literal unit is never a location literal. -/
theorem lit_unit_ne_loc (id : Nat) :
    Expr.lit (.unit) ≠ Expr.lit (.loc id) := by
  intro h
  injection h with h2
  cases h2

/-- A literal none is never a location literal. -/
theorem lit_none_ne_loc (id : Nat) :
    Expr.lit (.none) ≠ Expr.lit (.loc id) := by
  intro h
  injection h with h2
  cases h2

/-- The strict store fragment: ref constructors over leaves that cannot
carry a location (no free variables, literals that are never `.loc`).
This is the fragment in which returned locations are provably minted. -/
inductive RefStmtsStrict : Expr → Prop where
  | lam (n : Nat) (body : Expr) : RefStmtsStrict (.lam n body)
  | none_ : RefStmtsStrict .none_
  | lit (v : Morph.Core.Value) (hv : ∀ id, v ≠ .loc id) :
      RefStmtsStrict (.lit v)
  | refCreate (a : Expr) (cap : Morph.Core.Capability) (t : Morph.Core.Typ) :
      RefStmtsStrict a → RefStmtsStrict (.refCreate a cap t)
  | refLoad (a : Expr) : RefStmtsStrict a → RefStmtsStrict (.refLoad a)
  | refStore (a v : Expr) (t : Morph.Core.Typ) :
      RefStmtsStrict a → RefStmtsStrict v → RefStmtsStrict (.refStore a v t)
  | refFree (a : Expr) : RefStmtsStrict a → RefStmtsStrict (.refFree a)
  | refCast (a : Expr) (cap : Morph.Core.Capability) :
      RefStmtsStrict a → RefStmtsStrict (.refCast a cap)

/-- The empty store satisfies the invariant trivially. -/
theorem IdsBelow_empty : IdsBelow Memory.empty := by
  intro id h
  simp [Memory.empty] at h

/-- Allocation preserves the invariant: the fresh id is the head, the
old ids are below it. -/
theorem IdsBelow_allocate (m : Memory) (size alignment : Nat)
    (h : IdsBelow m) : IdsBelow (m.allocate size alignment).1 := by
  intro id hid
  have hblocks : (m.allocate size alignment).1.blocks =
      (⟨m.nextBlockId⟩, Block.make ⟨m.nextBlockId⟩ size alignment) ::
        m.blocks := rfl
  have hnext : (m.allocate size alignment).1.nextBlockId = m.nextBlockId + 1 :=
    rfl
  rw [hnext] at hid
  rw [hblocks]
  by_cases heq : id = m.nextBlockId
  · subst heq
    exact ⟨_, List.mem_cons.mpr (Or.inl rfl)⟩
  · have hlt : id < m.nextBlockId := by
      have hle : id ≤ m.nextBlockId := Nat.lt_succ_iff.mp hid
      exact Nat.lt_of_le_of_ne hle heq
    obtain ⟨b, hb⟩ := h id hlt
    exact ⟨b, List.mem_cons.mpr (Or.inr hb)⟩

/-- An update keeps every id present (the first component survives). -/
theorem mem_updateBlock_fst {bs : List (Core.BlockId × Block)}
    {id : Core.BlockId} {newB : Block} {q : Core.BlockId × Block}
    (hq : q ∈ bs) : ∃ b, (q.1, b) ∈ Memory.updateBlock bs id newB := by
  unfold Memory.updateBlock
  simp only [List.mem_map]
  obtain ⟨qid, qb⟩ := q
  refine ⟨(if qid == id then newB else qb), ⟨(qid, qb), hq, ?_⟩⟩
  by_cases hc : (qid == id) = true
  · simp only [hc, if_true]
    exact Prod.mk.injEq .. |>.mpr ⟨(beq_iff_eq.mp hc).symm, rfl⟩
  · simp only [hc, Bool.false_eq_true, if_false]

/-- Freeing preserves the invariant. -/
theorem IdsBelow_free (m : Memory) (id : Core.BlockId)
    (h : IdsBelow m) : IdsBelow (m.free id) := by
  have hnext : (m.free id).nextBlockId = m.nextBlockId := by
    unfold Memory.free
    split <;> rfl
  intro idb hid
  rw [hnext] at hid
  have h' := h idb hid
  unfold Memory.free at ⊢
  split
  · rename_i block hfind
    obtain ⟨b, hb⟩ := h'
    obtain ⟨b', hb'⟩ := mem_updateBlock_fst (id := id)
      (newB := Block.freeBlock block) hb
    exact ⟨b', hb'⟩
  · exact h'

/-- Writing preserves the invariant. -/
theorem IdsBelow_writeByte (m : Memory) (id : Core.BlockId) (off : Nat)
    (byte : MemByte) (h : IdsBelow m) : IdsBelow (m.writeByte id off byte) := by
  have hnext : (m.writeByte id off byte).nextBlockId = m.nextBlockId := by
    unfold Memory.writeByte
    split
    · split <;> rfl
    · rfl
  intro idb hid
  rw [hnext] at hid
  have h' := h idb hid
  unfold Memory.writeByte at ⊢
  split
  · rename_i block hfind
    split
    · rename_i hcond
      obtain ⟨b, hb⟩ := h'
      obtain ⟨b', hb'⟩ := mem_updateBlock_fst (id := id)
        (newB := Block.write block off byte) hb
      exact ⟨b', hb'⟩
    · exact h'
  · exact h'

/-- **Returned locations are live** (ADR-041's invariant): a strict-fragment
evaluation from a store satisfying the allocation invariant returns a
store satisfying it, and any location it returns names a live block —
authority is only minted. -/
theorem evalStore_loc_live (fuel : Nat) :
    ∀ (m : Memory) (ctx : Context) (e : Expr), RefStmtsStrict e →
      IdsBelow m → ∀ v m', evalStore fuel m ctx e = some (v, m') →
        IdsBelow m' ∧
          (∀ id, v = .lit (.loc id) → ∃ b, m'.getBlock? ⟨id⟩ = some b) := by
  induction fuel with
  | zero =>
      intro m ctx e hs hbelow v m' heval
      simp [evalStore] at heval
  | succ fuel ih =>
      intro m ctx e hs hbelow v m' heval
      cases hs with
      | lam n body =>
          simp [evalStore] at heval
          obtain ⟨rfl, rfl⟩ := heval
          exact ⟨hbelow, fun id hid => by cases hid⟩
      | none_ =>
          simp [evalStore] at heval
          obtain ⟨rfl, rfl⟩ := heval
          exact ⟨hbelow, fun id hid => absurd hid (lit_none_ne_loc id)⟩
      | lit val hv =>
          simp [evalStore] at heval
          obtain ⟨rfl, rfl⟩ := heval
          exact ⟨hbelow, fun id hid => by
            have h2 : val = .loc id := by injection hid
            exact absurd h2 (hv id)⟩
      | refCreate a cap t ha =>
          unfold evalStore at heval
          cases hsub : evalStore fuel m ctx a with
          | none => simp [hsub] at heval
          | some avm1 =>
              obtain ⟨av, m1⟩ := avm1
              obtain ⟨hb1, hloc1⟩ := ih m ctx a ha hbelow av m1 hsub
              cases av with
              | lit val =>
                  simp [hsub] at heval
                  obtain ⟨hv, hm'⟩ := heval
                  subst hv
                  subst hm'
                  refine ⟨IdsBelow_allocate _ _ _ hb1, ?_⟩
                  intro id hid
                  have hid'' : (m1.allocate 1 1).1.getBlock? ⟨id⟩ =
                      some (Block.make ⟨m1.nextBlockId⟩ 1 1) := by
                    have h2 : id = m1.nextBlockId := by
                      have h5 : (m1.allocate 1 1).2.id = id := by
                        injection hid with h3
                        injection h3
                      rw [← h5]
                      rfl
                    subst h2
                    have hblocks : (m1.allocate 1 1).1.blocks =
                        (⟨m1.nextBlockId⟩,
                          Block.make ⟨m1.nextBlockId⟩ 1 1) :: m1.blocks := rfl
                    show Memory.findBlock? (m1.allocate 1 1).1.blocks
                        ⟨m1.nextBlockId⟩ = _
                    rw [hblocks]
                    simp [Memory.findBlock?]
                  exact ⟨_, hid''⟩
              | _ => simp [hsub] at heval
      | refLoad a ha =>
          unfold evalStore at heval
          cases hsub : evalStore fuel m ctx a with
          | none => simp [hsub] at heval
          | some avm1 =>
              obtain ⟨av, m1⟩ := avm1
              obtain ⟨hb1, hloc1⟩ := ih m ctx a ha hbelow av m1 hsub
              cases av with
              | lit val =>
                  cases val with
                  | loc id0 =>
                      simp [hsub] at heval
                      split at heval
                      · rename_i byte hbyte
                        obtain ⟨rfl, rfl⟩ := heval
                        exact ⟨hb1, fun id hid => absurd hid (lit_int_ne_loc _ id)⟩
                      · simp at heval
                  | _ => simp [hsub] at heval
              | _ => simp [hsub] at heval
      | refStore a v0 t ha hv0 =>
          unfold evalStore at heval
          cases hsub : evalStore fuel m ctx a with
          | none => simp [hsub] at heval
          | some avm1 =>
              obtain ⟨av, m1⟩ := avm1
              obtain ⟨hb1, hloc1⟩ := ih m ctx a ha hbelow av m1 hsub
              cases hsub2 : evalStore fuel m1 ctx v0 with
              | none => simp [hsub, hsub2] at heval
              | some vvm2 =>
                  obtain ⟨vv, m2⟩ := vvm2
                  obtain ⟨hb2, hloc2⟩ := ih m1 ctx v0 hv0 hb1 vv m2 hsub2
                  cases av with
                  | lit val =>
                      cases val with
                      | loc id0 =>
                          cases vv with
                          | lit val2 =>
                              simp [hsub, hsub2] at heval
                              obtain ⟨rfl, rfl⟩ := heval
                              exact ⟨IdsBelow_writeByte _ _ _ _ hb2,
                                fun id hid => absurd hid (lit_unit_ne_loc id)⟩
                          | _ => simp [hsub, hsub2] at heval
                      | _ => simp [hsub, hsub2] at heval
                  | _ => simp [hsub, hsub2] at heval
      | refFree a ha =>
          unfold evalStore at heval
          cases hsub : evalStore fuel m ctx a with
          | none => simp [hsub] at heval
          | some avm1 =>
              obtain ⟨av, m1⟩ := avm1
              obtain ⟨hb1, hloc1⟩ := ih m ctx a ha hbelow av m1 hsub
              cases av with
              | lit val =>
                  cases val with
                  | loc id0 =>
                      simp [hsub] at heval
                      obtain ⟨rfl, rfl⟩ := heval
                      exact ⟨IdsBelow_free _ _ hb1, fun id hid => by
                        have h2 : Morph.Core.Value.unit = .loc id := by
                          injection hid
                        cases h2⟩
                  | _ => simp [hsub] at heval
              | _ => simp [hsub] at heval
      | refCast a cap ha =>
          have hsub := refCast_eq fuel m ctx a cap v m' heval
          obtain ⟨hb1, hloc1⟩ := ih m ctx a ha hbelow v m' hsub
          exact ⟨hb1, hloc1⟩

/-! ## The OCap lemmas (ADR-042) -/

/-- **Write authorization**: a write that actually changes a block's
bytes was permitted — the block held `iso` at the moment of the write. -/
theorem writeByte_changed_authorized (m : Memory) (id : Core.BlockId)
    (off : Nat) (byte : MemByte) {b b' : Block}
    (h : m.getBlock? id = some b)
    (h' : (m.writeByte id off byte).getBlock? id = some b')
    (hch : b'.bytes ≠ b.bytes) : b.canWrite = true := by
  unfold Memory.writeByte at h'
  simp only [h] at h'
  split at h'
  · rename_i hcond
    exact (Bool.and_eq_true ..).mp ((Bool.and_eq_true ..).mp hcond |>.1) |>.2
  · exfalso
    have hbb : b = b' := by
      rw [h] at h'
      exact Option.some.inj h'
    exact hch (by rw [hbb])

/-! ## The executable pins -/

/-- The cast keeps the location and the block's rights (identity until
the attenuation slice). -/
example : (evalStore 3 Memory.empty Context.empty
    (.refCast (.refCreate (.lit (.int 0)) .iso .intType) .val)).map
    (fun r => r.2.getBlock? ⟨0⟩ |>.map (·.rights)) =
    some (some [.iso, .val, .ref]) := rfl


/-- Creating a reference allocates a fresh block and yields its location. -/
example : (evalStore 2 Memory.empty Context.empty
    (.refCreate (.lit (.int 0)) .iso .intType)).map Prod.fst =
    some (.lit (.loc 0)) := rfl

/-- Storing then reading the byte back: the store cell roundtrips. -/
example : (evalStore 4 Memory.empty Context.empty
    (.refStore (.refCreate (.lit (.int 0)) .iso .intType)
      (.lit (.int 7)) .intType)).map
    (fun r => (r.2.readByte ⟨0⟩ 0)) = some (some (MemByte.value 7)) := rfl

/-- Freeing marks the block freed. -/
example : (evalStore 3 Memory.empty Context.empty
    (.refFree (.refCreate (.lit (.int 0)) .iso .intType))).map
    (fun r => r.2.getBlock? ⟨0⟩ |>.map (·.isAllocated)) =
    some (some false) := rfl

end Morph.StoreEval
