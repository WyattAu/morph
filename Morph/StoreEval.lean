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

/-! ## Block-list transport (the update's view) -/

/-- Block-id inequality, executably. -/
theorem beq_blockId_false {a b : Core.BlockId} (h : a ≠ b) : (a == b) = false := by
  cases hb : (a == b) with
  | false => rfl
  | true => exact absurd ((Morph.Core.beq_iff_eq_blockId ..).mp hb) h

/-- `find?` on an updated block list: the entry is replaced, the ids kept. -/
theorem find?_updateBlock_eq (bs : List (Core.BlockId × Block)) (id : Core.BlockId)
    (newB : Block) :
    (Memory.updateBlock bs id newB).find? (fun p => p.1 == id) =
      (bs.find? (fun p => p.1 == id)).map (fun _ => (id, newB)) := by
  induction bs with
  | nil => rfl
  | cons hd tl ih =>
      obtain ⟨q, qb⟩ := hd
      unfold Memory.updateBlock
      simp only [List.map_cons]
      by_cases hq : (q == id) = true
      · rw [if_pos hq]
        have hqid : q = id := (Morph.Core.beq_iff_eq_blockId ..).mp hq
        subst hqid
        simp
      · rw [if_neg hq]
        simp only [List.find?_cons, hq, Bool.false_eq_true, if_false]
        exact ih

/-- `find?` at an id the update does not touch. -/
theorem find?_updateBlock_ne (bs : List (Core.BlockId × Block)) (id id' : Core.BlockId)
    (hne : id' ≠ id) (newB : Block) :
    (Memory.updateBlock bs id newB).find? (fun p => p.1 == id') =
      bs.find? (fun p => p.1 == id') := by
  induction bs with
  | nil => rfl
  | cons hd tl ih =>
      obtain ⟨q, qb⟩ := hd
      unfold Memory.updateBlock
      simp only [List.map_cons]
      by_cases hq : (q == id) = true
      · rw [if_pos hq]
        have hqid : q = id := (Morph.Core.beq_iff_eq_blockId ..).mp hq
        subst q
        have h1 : (id == id') = false := beq_blockId_false (fun h => hne h.symm)
        simp only [List.find?_cons, h1]
        exact ih
      · rw [if_neg hq]
        simp only [List.find?_cons]
        cases hq' : (q == id') with
        | true => rfl
        | false => exact ih

/-- The updated store's view at the updated id. -/
theorem getBlock?_updateBlock_eq (m : Memory) (id : Core.BlockId) (newB : Block) :
    ({ m with blocks := Memory.updateBlock m.blocks id newB } : Memory).getBlock? id =
      (m.getBlock? id).map (fun _ => newB) := by
  unfold Memory.getBlock? Memory.findBlock?
  rw [find?_updateBlock_eq, Option.map_map]
  cases m.blocks.find? (fun p => p.1 == id) <;> rfl

/-- The updated store's view elsewhere. -/
theorem getBlock?_updateBlock_ne (m : Memory) (id id' : Core.BlockId)
    (hne : id' ≠ id) (newB : Block) :
    ({ m with blocks := Memory.updateBlock m.blocks id newB } : Memory).getBlock? id' =
      m.getBlock? id' := by
  unfold Memory.getBlock? Memory.findBlock?
  rw [find?_updateBlock_ne _ _ _ hne]

/-- Any id still present after an update was present before. -/
theorem getBlock?_updateBlock_some {m : Memory} {id id' : Core.BlockId} {newB : Block}
    {b' : Block} (h : ({ m with blocks := Memory.updateBlock m.blocks id newB } :
      Memory).getBlock? id' = some b') : ∃ b, m.getBlock? id' = some b := by
  by_cases hid : id' = id
  · subst hid
    rw [getBlock?_updateBlock_eq] at h
    cases hb : m.getBlock? id' with
    | none => rw [hb] at h; simp at h
    | some b => exact ⟨b, rfl⟩
  · rw [getBlock?_updateBlock_ne _ _ _ hid] at h
    exact ⟨b', h⟩

/-- Capability equality, executably. -/
theorem cap_eq_of_beq {a b : Morph.Core.Capability} (h : (a == b) = true) : a = b := by
  cases a <;> cases b <;> first
    | rfl
    | exact absurd h (by decide)

/-- A capability in a rights list, from the executable membership test. -/
theorem cap_mem_of_contains {cap : Morph.Core.Capability} {l : List Morph.Core.Capability}
    (h : l.contains cap = true) : cap ∈ l := by
  induction l with
  | nil => simp at h
  | cons x xs ih =>
      rw [List.contains_cons] at h
      rcases Bool.or_eq_true .. ▸ h with hx | hx
      · rw [List.mem_cons]
        left
        exact cap_eq_of_beq hx
      · rw [List.mem_cons]
        right
        exact ih hx

/-- The cast step (ADR-042): a cast at a location attenuates the block's
rights to exactly `cap` when held, and refuses otherwise; a cast of a
non-location is the identity. -/
def castAt (av : Expr) (m : Memory) (cap : Morph.Core.Capability) :
    Option (Expr × Memory) :=
  match av with
  | .lit (.loc id) =>
      match m.getBlock? ⟨id⟩ with
      | some b =>
          if b.rights.contains cap then
            some (av, { m with blocks := (Memory.updateBlock m.blocks ⟨id⟩
              ({ b with rights := [cap] } : Block)) })
          else none
      | none => none
  | _ => some (av, m)

/-- **The cast's spec** (ADR-042): on success the value is the operand's,
and the store is either the operand's or narrowed at the returned
location to exactly `[cap]` (the attenuation). -/
theorem castAt_spec {av : Expr} {m : Memory} {cap : Morph.Core.Capability}
    {v : Expr} {m' : Memory} (h : castAt av m cap = some (v, m')) :
    v = av ∧
      (m' = m ∨ ∃ id b, m.getBlock? ⟨id⟩ = some b ∧
        b.rights.contains cap = true ∧
        m' = { m with blocks := (Memory.updateBlock m.blocks ⟨id⟩
          ({ b with rights := [cap] } : Block)) }) := by
  cases av with
  | lit val =>
      cases val with
      | loc id =>
          unfold castAt at h
          cases hb : m.getBlock? ⟨id⟩ with
          | none => simp only [hb] at h; simp at h
          | some b =>
              cases hc : b.rights.contains cap with
              | false => simp only [hb, hc] at h; simp at h
              | true =>
                  simp only [hb, hc] at h
                  injection h with h1
                  injection h1 with h2 h3
                  exact ⟨h2.symm, Or.inr ⟨id, b, hb, hc, h3.symm⟩⟩
      | _ =>
          unfold castAt at h
          simp only [Option.some.injEq, Prod.mk.injEq] at h
          exact ⟨h.1.symm, Or.inl h.2.symm⟩
  | _ =>
      unfold castAt at h
      simp only [Option.some.injEq, Prod.mk.injEq] at h
      exact ⟨h.1.symm, Or.inl h.2.symm⟩

/-- The cast never removes a block: every id still resolves afterwards. -/
theorem castAt_getBlock? {av : Expr} {m : Memory} {cap : Morph.Core.Capability}
    {v : Expr} {m' : Memory} (h : castAt av m cap = some (v, m')) :
    ∀ (id : Core.BlockId) (b : Block), m.getBlock? id = some b →
      ∃ b', m'.getBlock? id = some b' := by
  obtain ⟨-, hm⟩ := castAt_spec h
  intro id b hb
  rcases hm with rfl | ⟨id0, b0, hb0, hcont, rfl⟩
  · exact ⟨b, hb⟩
  · by_cases hid : id = ⟨id0⟩
    · subst hid
      rw [getBlock?_updateBlock_eq]
      exact ⟨_, by rw [hb]; rfl⟩
    · rw [getBlock?_updateBlock_ne _ _ _ hid]
      exact ⟨b, hb⟩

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
    | .refCast a cap => do
        let (av, m1) ← evalStore fuel m ctx a
        castAt av m1 cap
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

/-- A successful bind splits into a successful first component and a
successful continuation. -/
theorem bind_some_spec {α β : Type} {f : Option α} {g : α → Option β} {y : β}
    (h : f.bind g = some y) : ∃ x, f = some x ∧ g x = some y := by
  cases f with
  | none => simp at h
  | some x => exact ⟨x, rfl, h⟩

/-- **The cast's decomposition**: a successful cast is a successful
operand evaluation followed by the cast step (ADR-042). -/
theorem refCast_spec (fuel : Nat) (m : Memory) (ctx : Context) (a : Expr)
    (cap : Morph.Core.Capability) (v : Expr) (m' : Memory)
    (heval : evalStore (fuel + 1) m ctx (.refCast a cap) = some (v, m')) :
    ∃ av m1, evalStore fuel m ctx a = some (av, m1) ∧ castAt av m1 cap = some (v, m') := by
  have h : (evalStore fuel m ctx a).bind
      (fun avm1 => match avm1 with | (av, m1) => castAt av m1 cap) = some (v, m') := heval
  obtain ⟨avm1, h1, h2⟩ := bind_some_spec h
  obtain ⟨av, m1⟩ := avm1
  exact ⟨av, m1, h1, h2⟩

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
          obtain ⟨av, m1, hsub, hcast⟩ := refCast_spec fuel m ctx a cap v m' heval
          obtain ⟨hb1, hloc1⟩ := ih m ctx a ha hbelow av m1 hsub
          obtain ⟨hv, hm'⟩ := castAt_spec hcast
          subst hv
          refine ⟨?_, ?_⟩
          · rcases hm' with rfl | ⟨id0, b0, hb0, hcont, rfl⟩
            · exact hb1
            · intro id hid
              obtain ⟨b, hb⟩ := hb1 id hid
              obtain ⟨b', hb'⟩ := mem_updateBlock_fst (q := (⟨id⟩, b))
                (id := ⟨id0⟩) (newB := ({ b0 with rights := [cap] } : Block)) hb
              exact ⟨b', hb'⟩
          · intro id hid
            obtain ⟨b0, hb0⟩ := hloc1 id hid
            obtain ⟨b', hb'⟩ := castAt_getBlock? hcast ⟨id⟩ b0 hb0
            exact ⟨b', hb'⟩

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

/-- Writing keeps the block's rights. -/
theorem Block.write_rights (b : Block) (off : Nat) (byte : MemByte) :
    (Block.write b off byte).rights = b.rights := by
  unfold Block.write
  split <;> rfl

/-- Freeing keeps the block's rights. -/
theorem Block.freeBlock_rights (b : Block) :
    (Block.freeBlock b).rights = b.rights := rfl

/-! ## Rights monotonicity (ADR-042's no-escalation invariant) -/

/-- Every block id sits below the allocation cursor (the Prop form of
`HeapSafe`'s `idsFresh`). -/
def IdsFresh (m : Memory) : Prop :=
  ∀ id b, m.getBlock? id = some b → id.id < m.nextBlockId

/-- The cursor's own id is not allocated. -/
theorem IdsFresh_getBlock?_fresh {m : Memory} (h : IdsFresh m) :
    m.getBlock? ⟨m.nextBlockId⟩ = none := by
  cases hb : m.getBlock? ⟨m.nextBlockId⟩ with
  | none => rfl
  | some b => exact absurd (h _ _ hb) (Nat.lt_irrefl _)

/-- ADR-042's no-escalation: every block that existed survives with at
most its rights (fresh blocks may be minted, pre-existing ones only
shrink). -/
def RightsMono (m m' : Memory) : Prop :=
  ∀ (id : Core.BlockId) (b : Block), m.getBlock? id = some b →
    ∃ b', m'.getBlock? id = some b' ∧ b'.rights.Sublist b.rights

theorem RightsMono.refl (m : Memory) : RightsMono m m := by
  intro id b hb
  exact ⟨b, hb, List.Sublist.refl _⟩

theorem RightsMono.trans {m1 m2 m3 : Memory} (h12 : RightsMono m1 m2)
    (h23 : RightsMono m2 m3) : RightsMono m1 m3 := by
  intro id b hb
  obtain ⟨b2, hb2, hs12⟩ := h12 id b hb
  obtain ⟨b3, hb3, hs23⟩ := h23 id b2 hb2
  exact ⟨b3, hb3, hs23.trans hs12⟩

/-- Looking up the head. -/
theorem findBlock?_cons_self (id : Core.BlockId) (b : Block)
    (bs : List (Core.BlockId × Block)) :
    Memory.findBlock? ((id, b) :: bs) id = some b := by
  unfold Memory.findBlock?
  rw [List.find?_cons]
  simp

/-- Looking up past the head. -/
theorem findBlock?_cons_ne {id0 id : Core.BlockId} (h : id0 ≠ id) (b : Block)
    (bs : List (Core.BlockId × Block)) :
    Memory.findBlock? ((id0, b) :: bs) id = Memory.findBlock? bs id := by
  unfold Memory.findBlock?
  rw [List.find?_cons]
  simp [beq_blockId_false h]

/-- Allocation keeps the old blocks verbatim (the fresh id is the head
and the cursor's own id is not allocated). -/
theorem getBlock?_allocate_old (m : Memory) (size alignment : Nat) (id : Core.BlockId)
    (b : Block) (h : m.getBlock? id = some b) (hid : id ≠ ⟨m.nextBlockId⟩) :
    (m.allocate size alignment).1.getBlock? id = some b := by
  show Memory.findBlock? ((⟨m.nextBlockId⟩,
    Block.make ⟨m.nextBlockId⟩ size alignment) :: m.blocks) id = some b
  rw [findBlock?_cons_ne (fun hc => hid hc.symm) (Block.make ⟨m.nextBlockId⟩ size alignment) m.blocks]
  exact h

theorem IdsFresh_empty : IdsFresh Memory.empty := by
  intro id b hb
  simp [Memory.empty, Memory.getBlock?, Memory.findBlock?] at hb

theorem IdsFresh_allocate (m : Memory) (size alignment : Nat) (h : IdsFresh m) :
    IdsFresh (m.allocate size alignment).1 := by
  intro id b hb
  have hb' : Memory.findBlock? ((⟨m.nextBlockId⟩,
      Block.make ⟨m.nextBlockId⟩ size alignment) :: m.blocks) id = some b := hb
  change id.id < m.nextBlockId + 1
  by_cases hq : id = ⟨m.nextBlockId⟩
  · subst hq
    rw [findBlock?_cons_self] at hb'
    exact Nat.lt_succ_self _
  · rw [findBlock?_cons_ne (fun hc => hq hc.symm) (Block.make ⟨m.nextBlockId⟩ size alignment) m.blocks] at hb'
    exact Nat.lt_succ_of_lt (h id b hb')

theorem IdsFresh_free (m : Memory) (id : Core.BlockId) (h : IdsFresh m) :
    IdsFresh (m.free id) := by
  have hnext : (m.free id).nextBlockId = m.nextBlockId := by
    unfold Memory.free
    split <;> rfl
  intro id' b' hb'
  rw [hnext]
  unfold Memory.free at hb'
  split at hb'
  · rename_i block hfind
    obtain ⟨b, hb⟩ := getBlock?_updateBlock_some (m := m) (id := id)
      (newB := Block.freeBlock block) hb'
    exact h id' b hb
  · exact h id' b' hb'

theorem IdsFresh_writeByte (m : Memory) (id : Core.BlockId) (off : Nat)
    (byte : MemByte) (h : IdsFresh m) : IdsFresh (m.writeByte id off byte) := by
  have hnext : (m.writeByte id off byte).nextBlockId = m.nextBlockId := by
    unfold Memory.writeByte
    split
    · split <;> rfl
    · rfl
  intro id' b' hb'
  rw [hnext]
  unfold Memory.writeByte at hb'
  split at hb'
  · rename_i block hfind
    split at hb'
    · obtain ⟨b, hb⟩ := getBlock?_updateBlock_some (m := m) (id := id)
        (newB := Block.write block off byte) hb'
      exact h id' b hb
    · exact h id' b' hb'
  · exact h id' b' hb'

theorem IdsFresh_castAt {av : Expr} {m : Memory} {cap : Morph.Core.Capability}
    {v : Expr} {m' : Memory} (h : castAt av m cap = some (v, m'))
    (hf : IdsFresh m) : IdsFresh m' := by
  obtain ⟨-, hm⟩ := castAt_spec h
  intro id b' hb'
  rcases hm with rfl | ⟨id0, b0, hb0, hcont, rfl⟩
  · exact hf id b' hb'
  · have hnext : ({ m with blocks := (Memory.updateBlock m.blocks ⟨id0⟩
        ({ b0 with rights := [cap] } : Block)) } : Memory).nextBlockId =
        m.nextBlockId := rfl
    rw [hnext]
    obtain ⟨b, hb⟩ := getBlock?_updateBlock_some hb'
    exact hf id b hb

/-- Allocation's rights view. -/
theorem allocate_rights (m : Memory) (size alignment : Nat) (h : IdsFresh m) :
    RightsMono m (m.allocate size alignment).1 := by
  intro id b hb
  by_cases hid : id = ⟨m.nextBlockId⟩
  · subst hid
    rw [IdsFresh_getBlock?_fresh h] at hb
    exact absurd hb (by simp)
  · exact ⟨b, getBlock?_allocate_old m size alignment id b hb hid, List.Sublist.refl _⟩

/-- Freeing's rights view. -/
theorem free_rights (m : Memory) (id : Core.BlockId) : RightsMono m (m.free id) := by
  intro id' b hb
  unfold Memory.free at *
  split
  · rename_i block hfind
    by_cases hid : id' = id
    · rw [hid] at hb ⊢
      rw [getBlock?_updateBlock_eq]
      have hb' : m.getBlock? id = some block := hfind
      rw [hb']
      have hbb : b = block := by rw [hb'] at hb; exact (Option.some.inj hb).symm
      subst hbb
      exact ⟨_, rfl, by rw [Block.freeBlock_rights]; exact List.Sublist.refl _⟩
    · rw [getBlock?_updateBlock_ne _ _ _ hid]
      exact ⟨b, hb, List.Sublist.refl _⟩
  · exact ⟨b, hb, List.Sublist.refl _⟩

/-- Writing's rights view. -/
theorem writeByte_rights (m : Memory) (id : Core.BlockId) (off : Nat) (byte : MemByte) :
    RightsMono m (m.writeByte id off byte) := by
  intro id' b hb
  unfold Memory.writeByte at *
  split
  · rename_i block hfind
    split
    · rename_i hcond
      by_cases hid : id' = id
      · rw [hid] at hb ⊢
        rw [getBlock?_updateBlock_eq]
        have hb' : m.getBlock? id = some block := hfind
        rw [hb']
        have hbb : b = block := by rw [hb'] at hb; exact (Option.some.inj hb).symm
        subst hbb
        exact ⟨_, rfl, by rw [Block.write_rights]; exact List.Sublist.refl _⟩
      · rw [getBlock?_updateBlock_ne _ _ _ hid]
        exact ⟨b, hb, List.Sublist.refl _⟩
    · exact ⟨b, hb, List.Sublist.refl _⟩
  · exact ⟨b, hb, List.Sublist.refl _⟩

/-- The cast's rights view. -/
theorem castAt_rights {av : Expr} {m : Memory} {cap : Morph.Core.Capability}
    {v : Expr} {m' : Memory} (h : castAt av m cap = some (v, m')) :
    RightsMono m m' := by
  obtain ⟨-, hm⟩ := castAt_spec h
  intro id b hb
  rcases hm with rfl | ⟨id0, b0, hb0, hcont, rfl⟩
  · exact ⟨b, hb, List.Sublist.refl _⟩
  · by_cases hid : id = ⟨id0⟩
    · rw [hid] at hb ⊢
      rw [getBlock?_updateBlock_eq]
      have hbb : b = b0 := by rw [hb0] at hb; exact (Option.some.inj hb).symm
      rw [hbb]
      exact ⟨{ b0 with rights := [cap] }, by rw [hb0]; rfl,
        List.singleton_sublist.mpr (cap_mem_of_contains hcont)⟩
    · rw [getBlock?_updateBlock_ne _ _ _ hid]
      exact ⟨b, hb, List.Sublist.refl _⟩

/-- **Rights monotonicity** (ADR-042's no-escalation, proved): a
`RefStmts` evaluation from a store whose ids are below the cursor keeps
the cursor invariant and can only attenuate rights. -/
theorem evalStore_rights_mono (fuel : Nat) :
    ∀ (m : Memory) (ctx : Context) (e : Expr), RefStmts e → IdsFresh m →
      ∀ v m', evalStore fuel m ctx e = some (v, m') →
        IdsFresh m' ∧ RightsMono m m' := by
  induction fuel with
  | zero =>
      intro m ctx e hs hf v m' heval
      simp [evalStore] at heval
  | succ fuel ih =>
      intro m ctx e hs hf v m' heval
      cases hs with
      | bvar n =>
          cases hv : ctx.getBv? n with
          | none => simp [evalStore, hv] at heval
          | some val =>
              simp [evalStore, hv] at heval
              obtain ⟨rfl, rfl⟩ := heval
              exact ⟨hf, RightsMono.refl m⟩
      | fvar name =>
          cases hv : ctx.getFv? name with
          | none => simp [evalStore, hv] at heval
          | some val =>
              simp [evalStore, hv] at heval
              obtain ⟨rfl, rfl⟩ := heval
              exact ⟨hf, RightsMono.refl m⟩
      | lit val =>
          simp [evalStore] at heval
          obtain ⟨rfl, rfl⟩ := heval
          exact ⟨hf, RightsMono.refl m⟩
      | lam n body =>
          simp [evalStore] at heval
          obtain ⟨rfl, rfl⟩ := heval
          exact ⟨hf, RightsMono.refl m⟩
      | none_ =>
          simp [evalStore] at heval
          obtain ⟨rfl, rfl⟩ := heval
          exact ⟨hf, RightsMono.refl m⟩
      | refCreate a cap t ha =>
          unfold evalStore at heval
          cases hsub : evalStore fuel m ctx a with
          | none => simp [hsub] at heval
          | some avm1 =>
              obtain ⟨av, m1⟩ := avm1
              obtain ⟨hf1, hrm1⟩ := ih m ctx a ha hf av m1 hsub
              cases av with
              | lit val =>
                  simp [hsub] at heval
                  obtain ⟨rfl, rfl⟩ := heval
                  exact ⟨IdsFresh_allocate m1 1 1 hf1,
                    RightsMono.trans hrm1 (allocate_rights m1 1 1 hf1)⟩
              | _ => simp [hsub] at heval
      | refLoad a ha =>
          unfold evalStore at heval
          cases hsub : evalStore fuel m ctx a with
          | none => simp [hsub] at heval
          | some avm1 =>
              obtain ⟨av, m1⟩ := avm1
              obtain ⟨hf1, hrm1⟩ := ih m ctx a ha hf av m1 hsub
              cases av with
              | lit val =>
                  cases val with
                  | loc id =>
                      simp [hsub] at heval
                      split at heval
                      · obtain ⟨-, rfl⟩ := heval
                        exact ⟨hf1, hrm1⟩
                      · simp at heval
                  | _ => simp [hsub] at heval
              | _ => simp [hsub] at heval
      | refStore a v0 t ha hv0 =>
          unfold evalStore at heval
          cases hsub : evalStore fuel m ctx a with
          | none => simp [hsub] at heval
          | some avm1 =>
              obtain ⟨av, m1⟩ := avm1
              obtain ⟨hf1, hrm1⟩ := ih m ctx a ha hf av m1 hsub
              cases hsub2 : evalStore fuel m1 ctx v0 with
              | none => simp [hsub, hsub2] at heval
              | some vvm2 =>
                  obtain ⟨vv, m2⟩ := vvm2
                  obtain ⟨hf2, hrm2⟩ := ih m1 ctx v0 hv0 hf1 vv m2 hsub2
                  cases av with
                  | lit val =>
                      cases val with
                      | loc id =>
                          cases vv with
                          | lit val2 =>
                              simp [hsub, hsub2] at heval
                              obtain ⟨rfl, rfl⟩ := heval
                              exact ⟨IdsFresh_writeByte m2 ⟨id⟩ 0 _ hf2,
                                RightsMono.trans (RightsMono.trans hrm1 hrm2)
                                  (writeByte_rights m2 ⟨id⟩ 0 _)⟩
                          | _ => simp [hsub, hsub2] at heval
                      | _ => simp [hsub, hsub2] at heval
                  | _ => simp [hsub, hsub2] at heval
      | refFree a ha =>
          unfold evalStore at heval
          cases hsub : evalStore fuel m ctx a with
          | none => simp [hsub] at heval
          | some avm1 =>
              obtain ⟨av, m1⟩ := avm1
              obtain ⟨hf1, hrm1⟩ := ih m ctx a ha hf av m1 hsub
              cases av with
              | lit val =>
                  cases val with
                  | loc id =>
                      simp [hsub] at heval
                      obtain ⟨rfl, rfl⟩ := heval
                      exact ⟨IdsFresh_free m1 ⟨id⟩ hf1,
                        RightsMono.trans hrm1 (free_rights m1 ⟨id⟩)⟩
                  | _ => simp [hsub] at heval
              | _ => simp [hsub] at heval
      | refCast a cap ha =>
          obtain ⟨av, m1, hsub, hcast⟩ := refCast_spec fuel m ctx a cap v m' heval
          obtain ⟨hf1, hrm1⟩ := ih m ctx a ha hf av m1 hsub
          exact ⟨IdsFresh_castAt hcast hf1, RightsMono.trans hrm1 (castAt_rights hcast)⟩

/-! ## The executable pins -/

/-- A cast to a held capability attenuates the block's rights to exactly
it. -/
example : (evalStore 3 Memory.empty Context.empty
    (.refCast (.refCreate (.lit (.int 0)) .iso .intType) .val)).map
    (fun r => r.2.getBlock? ⟨0⟩ |>.map (·.rights)) =
    some (some [.val]) := rfl

/-- The attenuation chain: after narrowing to `val`, the `iso` cast
refuses — rights never re-widen. -/
example : (evalStore 5 Memory.empty Context.empty
    (.refCast (.refCast (.refCreate (.lit (.int 0)) .iso .intType) .val)
      .iso)).isNone = true := rfl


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
