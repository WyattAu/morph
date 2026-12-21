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
  | .refCreate _a _ _ => true
  | .refLoad _a => true
  | .refStore _a _v _ => true
  | .refFree _a => true
  | .refCast _a _ => true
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
        simp only [List.find?_cons, hq]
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
      (m' = m ∨ ∃ id b, av = .lit (.loc id) ∧ m.getBlock? ⟨id⟩ = some b ∧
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
                  exact ⟨h2.symm, Or.inr ⟨id, b, rfl, hb, hc, h3.symm⟩⟩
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
  rcases hm with rfl | ⟨id0, b0, _, hb0, hcont, rfl⟩
  · exact ⟨b, hb⟩
  · by_cases hid : id = ⟨id0⟩
    · subst hid
      rw [getBlock?_updateBlock_eq]
      exact ⟨_, by rw [hb]; rfl⟩
    · rw [getBlock?_updateBlock_ne _ _ _ hid]
      exact ⟨b, hb⟩

mutual
/-- The store-threaded evaluator (ADR-039): the ref arms over the
authority's accessors, the pure leaves, the container arms (let_, if,
block), and the catch-all delegation. -/
def evalStore (fuel : Nat) (m : Memory) (ctx : Context) (e : Expr) :
    Option (Expr × Memory) :=
  match fuel, m, ctx, e with
  | 0, _, _, _ => none
  | fuel + 1, m, ctx, e =>
    match e with
    | .bvar n => (ctx.getBv? n).map (·, m)
    | .fvar name => (ctx.getFv? name).map (·, m)
    | .lit v => some (.lit v, m)
    | .lam n body => some (.lam n body, m)
    | .none_ => some (.lit .none, m)
    | .refCreate a _cap t => do
        let (av, m1) ← evalStore fuel m ctx a
        match av with
        | .lit _ =>
            -- ADR-043's typed cell: the block's size is the type's
            -- layout (one shared `layoutOf`); the runtime's alignment-1
            -- discipline. Offset-0 access is unchanged.
            let (m2, id) := m1.allocate (Morph.Memory.layoutOf t).1 1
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
    | .let_ a b => do
        let (av, m1) ← evalStore fuel m ctx a
        evalStore fuel m1 (ctx.pushBv av) b
    | .ifThenElse c t f => do
        let (cv, m1) ← evalStore fuel m ctx c
        match cv with
        | .lit (.bool true) => evalStore fuel m1 ctx t
        | .lit (.bool false) => evalStore fuel m1 ctx f
        | _ => none
    | .block es =>
        -- ADR-039's bridge, the block case: the elements thread the
        -- store and the result is the last element's value (unit when
        -- empty), element-for-element aligned with the pure evaluator
        -- (whose `.block` maps its elements at `fuel` — the dispatch
        -- consumes the level). The tail recurses at `fuel + 1` so every
        -- element evaluates at the same fuel on both sides.
        match es with
        | [] => some (.lit .unit, m)
        | [e] => evalStore fuel m ctx e
        | e :: (e' :: es'') => do
            let (_, m1) ← evalStore fuel m ctx e
            evalStore (fuel + 1) m1 ctx (.block (e' :: es''))
    | _ => (Morph.Executable.evalWithFuel (fuel + 1) ctx e).map (·, m)
termination_by (fuel, sizeOf e)

/-- Evaluate a sequence of expressions in order, threading the store:
the multi-step shape of a statement list (each element gets the full
fuel; a failure anywhere is a failure of the sequence). -/
def evalStoreSeq : Nat → Memory → Context → List Expr →
    Option (List Expr × Memory)
  | _, m, _, [] => some ([], m)
  | 0, _, _, _ => none
  | fuel + 1, m, ctx, e :: es => do
      let (v, m1) ← evalStore fuel m ctx e
      let (vs, m2) ← evalStoreSeq fuel m1 ctx es
      some (v :: vs, m2)
end

/-- The block arm's equations, spelled out: the WF equation set has a
catch-all whose pattern overlaps the block arm's, so `simp only
[evalStore]` is not deterministic on block expressions. These lemmas pin
the three shapes (the `eq_def` rewrite plus the kernel's reduction never
picks the wrong equation). -/
theorem getLast!_cons_cons_id (v w : Expr) (ws : List Expr) :
    (v :: w :: ws).getLast! = (w :: ws).getLast! := by
  rw [List.getLast!_cons_eq_getLastD, List.getLast!_cons_eq_getLastD]
  cases ws <;> rfl

theorem evalStore_block_nil (fuel : Nat) (m : Memory) (ctx : Context) :
    evalStore fuel.succ m ctx (.block []) = some (.lit .unit, m) := by
  rw [evalStore.eq_def fuel.succ m ctx (Expr.block [])]

theorem evalStore_block_singleton (fuel : Nat) (m : Memory) (ctx : Context)
    (e : Expr) :
    evalStore fuel.succ m ctx (.block [e]) = evalStore fuel m ctx e := by
  rw [evalStore.eq_def fuel.succ m ctx (Expr.block [e])]

theorem evalStore_block_cons (fuel : Nat) (m : Memory) (ctx : Context)
    (e e' : Expr) (es'' : List Expr) :
    evalStore fuel.succ m ctx (.block (e :: e' :: es'')) =
      (evalStore fuel m ctx e).bind (fun p =>
        match p with
        | (_, m1) => evalStore fuel.succ m1 ctx (.block (e' :: es''))) := by
  rw [evalStore.eq_def fuel.succ m ctx (Expr.block (e :: e' :: es''))]
  rfl

/-- **The frame lemma's size form** (ADR-039's bridge): for store-free
expressions, the store-aware evaluator is the pure evaluator with the
store threaded unchanged.

The induction is on the expression's size with the fuel quantified
inside: the block arm recurses on the tail block at the same fuel over a
smaller expression, so the size-IH applies at any fuel. -/
theorem evalStore_frame_size (n : Nat) :
    ∀ (fuel : Nat) (m : Memory) (ctx : Context) (e : Expr), sizeOf e < n →
      hasRef e = false →
      evalStore fuel m ctx e = (Morph.Executable.evalWithFuel fuel ctx e).map (·, m) := by
  induction n with
  | zero =>
      intro fuel m ctx e hn _
      omega
  | succ n ih =>
      intro fuel m ctx e hn href
      cases e with
      | let_ a b =>
          simp only [hasRef, Bool.or_eq_false_iff] at href
          obtain ⟨hha, hhb⟩ := href
          have hEq : sizeOf (Expr.let_ a b) = 1 + sizeOf a + sizeOf b := by simp
          cases fuel with
          | zero => simp [evalStore, Morph.Executable.evalWithFuel]
          | succ fuel' =>
              simp only [evalStore]
              simp only [Morph.Executable.evalWithFuel]
              rw [ih fuel' m ctx a (by omega) hha]
              cases hx : Morph.Executable.evalWithFuel fuel' ctx a with
              | none => rfl
              | some v1 =>
                  simp only [Bind.bind, Option.map_some, Option.bind_some]
                  rw [ih fuel' m (ctx.pushBv v1) b (by omega) hhb]
      | ifThenElse c t f =>
          simp only [hasRef, Bool.or_eq_false_iff] at href
          obtain ⟨⟨hhc, hht⟩, hhf⟩ := href
          have hEq : sizeOf (Expr.ifThenElse c t f)
              = 1 + sizeOf c + sizeOf t + sizeOf f := by simp
          cases fuel with
          | zero => simp [evalStore, Morph.Executable.evalWithFuel]
          | succ fuel' =>
              simp only [evalStore]
              simp only [Morph.Executable.evalWithFuel]
              rw [ih fuel' m ctx c (by omega) hhc]
              cases hx : Morph.Executable.evalWithFuel fuel' ctx c with
              | none => rfl
              | some cv =>
                  cases cv with
                  | lit v =>
                      cases v with
                      | bool bl =>
                          cases bl
                          · simp only [Bind.bind, Option.map_some, Option.bind_some]
                            rw [ih fuel' m ctx f (by omega) hhf]
                          · simp only [Bind.bind, Option.map_some, Option.bind_some]
                            rw [ih fuel' m ctx t (by omega) hht]
                      | _ => rfl
                  | _ => rfl
      | block es =>
          have hEqB : sizeOf (Expr.block es) = 1 + sizeOf es := by simp
          have hsz : sizeOf es < n := by omega
          cases es with
          | nil =>
              cases fuel <;>
                simp [evalStore, Morph.Executable.evalWithFuel, List.mapM_nil]
          | cons e' es' =>
              simp only [hasRef, hasRefList, Bool.or_eq_false_iff] at href
              obtain ⟨he', hrest⟩ := href
              have hEqB' : sizeOf (Expr.block (e' :: es'))
                  = 1 + sizeOf (e' :: es') := by simp
              have hEqC : sizeOf (e' :: es') = 1 + sizeOf e' + sizeOf es' := by simp
              have hEqB2 : sizeOf (Expr.block es') = 1 + sizeOf es' := by simp
              have he'1 : sizeOf e' < n := by omega
              have hszT : sizeOf (Expr.block es') < n := by omega
              have hhrest : hasRef (Expr.block es') = false := by
                simpa only [hasRef] using hrest
              cases es' with
              | nil =>
                  -- the singleton block: the element's value, store threaded
                  cases fuel with
                  | zero => simp [evalStore, Morph.Executable.evalWithFuel]
                  | succ fuel' =>
                      simp only [evalStore]
                      rw [ih fuel' m ctx e' he'1 he']
                      simp only [Morph.Executable.evalWithFuel, List.mapM_cons,
                        List.mapM_nil]
                      cases hx : Morph.Executable.evalWithFuel fuel' ctx e' with
                      | none => rfl
                      | some v => simp [Bind.bind, Option.bind_some, Option.map_some]
              | cons e'' es'' =>
                  -- the ≥2 block: the head is discarded, the tail block
                  -- recursed at the same fuel over a smaller expression
                  cases fuel with
                  | zero => simp [evalStore, Morph.Executable.evalWithFuel]
                  | succ fuel' =>
                      rw [evalStore_block_cons]
                      rw [ih fuel' m ctx e' he'1 he']
                      simp only [Morph.Executable.evalWithFuel, List.mapM_cons]
                      cases hx : Morph.Executable.evalWithFuel fuel' ctx e' with
                      | none => simp
                      | some v =>
                          simp only [Bind.bind, Option.map_some, Option.bind_some]
                          -- the tail occurrence now has the concrete store:
                          rw [ih fuel'.succ m ctx (.block (e'' :: es'')) hszT hhrest]
                          simp only [Morph.Executable.evalWithFuel]
                          -- a nonempty mapM is never `some []`: the last-element
                          -- match then identifies both sides' last values
                          have hne : (e'' :: es'').mapM
                              (fun x => Morph.Executable.evalWithFuel fuel' ctx x) ≠
                              some [] := by
                            simp only [List.mapM_cons]
                            intro hcon
                            cases hf : Morph.Executable.evalWithFuel fuel' ctx e'' with
                            | none => rw [hf] at hcon; simp at hcon
                            | some w =>
                                rw [hf] at hcon
                                simp only [Bind.bind, Option.bind_some,
                                  Option.map_some] at hcon
                                cases hrest2 : es''.mapM
                                    (fun x => Morph.Executable.evalWithFuel fuel' ctx x) with
                                | none => rw [hrest2] at hcon; simp at hcon
                                | some vs0 => rw [hrest2] at hcon; simp at hcon
                          cases hm : (e'' :: es'').mapM
                              (fun x => Morph.Executable.evalWithFuel fuel' ctx x) with
                          | none =>
                              -- the goal's bind-chain is mapM's unfold with
                              -- `pure`; rewrite it to none, both sides reduce
                              have hfold0 : ((Morph.Executable.evalWithFuel fuel' ctx e'').bind
                                  fun x =>
                                    (List.mapM (Morph.Executable.evalWithFuel fuel' ctx) es'').bind
                                      fun xs => pure (x :: xs)) = none := by
                                have hm' := hm
                                rw [List.mapM_cons] at hm'
                                exact hm'
                              rw [hfold0]
                              simp
                          | some vs =>
                              have hxs : vs ≠ [] := fun h0 => hne (by rw [hm, h0])
                              cases vs with
                              | nil => exact absurd rfl hxs
                              | cons w vs0 =>
                                  -- the last element of a 2+ list is the
                                  -- tail's last (getLast!_cons_cons_id)
                                  have hfold2 : ((Morph.Executable.evalWithFuel fuel' ctx e'').bind
                                      fun x =>
                                        (List.mapM (Morph.Executable.evalWithFuel fuel' ctx) es'').bind
                                          fun xs => pure (x :: xs)) = some (w :: vs0) := by
                                    have hm' := hm
                                    rw [List.mapM_cons] at hm'
                                    exact hm'
                                  rw [hfold2]
                                  simp [getLast!_cons_cons_id]
      | _ =>
          cases fuel <;>
            simp [hasRef, evalStore, Morph.Executable.evalWithFuel] at *

/-- **The frame lemma** (ADR-039's bridge): for store-free expressions,
the store-aware evaluator is the pure evaluator with the store threaded
unchanged — every existing theorem keeps its scope. -/
theorem evalStore_frame (fuel : Nat) (m : Memory) (ctx : Context)
    (e : Expr) (h : hasRef e = false) :
    evalStore fuel m ctx e = (Morph.Executable.evalWithFuel fuel ctx e).map (·, m) :=
  evalStore_frame_size (sizeOf e + 1) fuel m ctx e (Nat.lt_succ_self _) h

/-- The store-threaded evaluator is a function of its inputs:
congruence on equal arguments (the bisimulations' determinism step). -/
theorem evalStore_congr {f1 f2 : Nat} {m1 m2 : Memory} {c1 c2 : Context}
    {e1 e2 : Expr} (hf : f1 = f2) (hm : m1 = m2) (hc : c1 = c2)
    (he : e1 = e2) : evalStore f1 m1 c1 e1 = evalStore f2 m2 c2 e2 := by
  subst hf hm hc he
  rfl

/-- Determinism, as consumed by the two-run bisimulations: two results of
one evaluation are equal. -/
theorem evalStore_det {f : Nat} {m : Memory} {c : Context} {e : Expr}
    {r1 r2 : Option (Expr × Memory)}
    (h1 : evalStore f m c e = r1) (h2 : evalStore f m c e = r2) : r1 = r2 :=
  h1.symm.trans h2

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
          have hbid : (m1.allocate (Morph.Memory.layoutOf t).1 1).2 = ⟨m1.nextBlockId⟩ := rfl
          have hblocks : (m1.allocate (Morph.Memory.layoutOf t).1 1).1.blocks =
              (⟨m1.nextBlockId⟩,
                Block.make ⟨m1.nextBlockId⟩ (Morph.Memory.layoutOf t).1 1) ::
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
          refine ⟨Block.make ⟨m1.nextBlockId⟩ (Morph.Memory.layoutOf t).1 1, ?_⟩
          show Memory.findBlock? (m1.allocate (Morph.Memory.layoutOf t).1 1).1.blocks
            ⟨m1.nextBlockId⟩ = some (Block.make ⟨m1.nextBlockId⟩ (Morph.Memory.layoutOf t).1 1)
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
  simp only [evalStore] at heval
  obtain ⟨avm1, h1, h2⟩ := bind_some_spec heval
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

/-- The never-refusing fragment of the store evaluator: literals, lambdas,
and `none` evaluate under any store and context — one step of fuel always
succeeds with the store unchanged. -/
inductive NeverRefuses : Expr → Prop where
  | lit (v : Morph.Core.Value) : NeverRefuses (.lit v)
  | lam (n : Nat) (body : Expr) : NeverRefuses (.lam n body)
  | none_ : NeverRefuses .none_

/-- A member of the never-refusing fragment evaluates in one step. -/
theorem NeverRefuses.evalStore (fuel : Nat) :
    ∀ (m : Memory) (ctx : Context) (e : Expr), NeverRefuses e →
      ∃ v m', evalStore (fuel + 1) m ctx e = some (v, m') := by
  intro m ctx e h
  cases h with
  | lit v => exact ⟨.lit v, m, by
      rw [evalStore.eq_def (fuel + 1) m ctx (Expr.lit v)]⟩
  | lam n body => exact ⟨.lam n body, m, by
      rw [evalStore.eq_def (fuel + 1) m ctx (Expr.lam n body)]⟩
  | none_ => exact ⟨.lit .none, m, by
      rw [evalStore.eq_def (fuel + 1) m ctx Expr.none_]⟩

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
                  have hid'' : (m1.allocate (Morph.Memory.layoutOf t).1 1).1.getBlock? ⟨id⟩ =
                      some (Block.make ⟨m1.nextBlockId⟩ (Morph.Memory.layoutOf t).1 1) := by
                    have h2 : id = m1.nextBlockId := by
                      have h5 : (m1.allocate (Morph.Memory.layoutOf t).1 1).2.id = id := by
                        injection hid with h3
                        injection h3
                      rw [← h5]
                      rfl
                    subst h2
                    have hblocks : (m1.allocate (Morph.Memory.layoutOf t).1 1).1.blocks =
                        (⟨m1.nextBlockId⟩,
                          Block.make ⟨m1.nextBlockId⟩ (Morph.Memory.layoutOf t).1 1) ::
                          m1.blocks := rfl
                    show Memory.findBlock? (m1.allocate (Morph.Memory.layoutOf t).1 1).1.blocks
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
          · rcases hm' with rfl | ⟨id0, b0, _, hb0, hcont, rfl⟩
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

/-- A block resolved by the store is in its list. -/
theorem mem_of_getBlock? {m : Memory} {id : Core.BlockId} {b : Block}
    (h : m.getBlock? id = some b) : (id, b) ∈ m.blocks := by
  unfold Memory.getBlock? Memory.findBlock? at h
  obtain ⟨q, hq, hqb⟩ := Option.map_eq_some_iff.mp h
  obtain ⟨qid, qb⟩ := q
  simp only at hqb
  have hpred := List.find?_some hq
  have hqid : qid = id := (Morph.Core.beq_iff_eq_blockId ..).mp hpred
  subst hqid
  subst hqb
  exact List.mem_of_find?_eq_some hq

/-- A listed block is resolvable. -/
theorem getBlock?_some_of_mem {bs : List (Core.BlockId × Block)} {id : Core.BlockId}
    {b : Block} (h : (id, b) ∈ bs) : ∃ b', Memory.findBlock? bs id = some b' := by
  cases hq : bs.find? (fun p => p.1 == id) with
  | none =>
      rw [List.find?_eq_none] at hq
      have hz := hq (id, b) h
      simp at hz
  | some q =>
      refine ⟨q.2, ?_⟩
      unfold Memory.findBlock?
      rw [hq]
      rfl

/-- `IdsBelow` in resolving form: every id below the cursor resolves. -/
theorem IdsBelow_getBlock?_some {m : Memory} (h : IdsBelow m) {id : Nat}
    (hid : id < m.nextBlockId) : ∃ b, m.getBlock? ⟨id⟩ = some b := by
  obtain ⟨b, hb⟩ := h id hid
  exact getBlock?_some_of_mem hb

/-- An update keeps the id map: `updateBlock` never renames a pair. -/
theorem updateBlock_fst_map (bs : List (Core.BlockId × Block)) (id : Core.BlockId)
    (b : Block) : (Memory.updateBlock bs id b).map (·.1) = bs.map (·.1) := by
  induction bs with
  | nil => rfl
  | cons hd tl ih =>
      obtain ⟨q, qb⟩ := hd
      rw [show Memory.updateBlock ((q, qb) :: tl) id b =
          (if (q == id) = true then (id, b) else (q, qb)) :: Memory.updateBlock tl id b
        from rfl]
      simp only [List.map_cons]
      rw [ih]
      by_cases hq : (q == id) = true
      · rw [if_pos hq]
        have hqid : q = id := (Morph.Core.beq_iff_eq_blockId ..).mp hq
        rw [hqid]
      · rw [if_neg hq]

/-- **The store's exact id set**: under both cursor invariants a block
resolves at an id exactly when the id is below the cursor. -/
theorem getBlock?_iff_of_invariants {m : Memory} (h1 : IdsBelow m) (h2 : IdsFresh m)
    {id : Core.BlockId} :
    (∃ b, m.getBlock? id = some b) ↔ id.id < m.nextBlockId := by
  constructor
  · rintro ⟨b, hb⟩
    exact h2 id b hb
  · intro h
    exact IdsBelow_getBlock?_some h1 h

/-- `HeapSafe`'s freshness clause is the cursor invariant. -/
theorem IdsFresh_of_heapSafe {m : Memory} (h : Memory.HeapSafe m) : IdsFresh m := by
  obtain ⟨-, -, hi⟩ := h
  intro id b hb
  have hmem := mem_of_getBlock? hb
  have hlt := (List.all_eq_true.mp hi) (id, b) hmem
  exact of_decide_eq_true hlt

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
  rcases hm with rfl | ⟨id0, b0, _, hb0, hcont, rfl⟩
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
  rcases hm with rfl | ⟨id0, b0, _, hb0, hcont, rfl⟩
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

/-- Allocation preserves rights monotonicity (with the cursor invariant:
the fresh id is above every old one, so no old block is shadowed). -/
theorem RightsMono.allocate (m : Memory) (size alignment : Nat) (hf : IdsFresh m) :
    RightsMono m (m.allocate size alignment).1 := by
  intro id b hb
  refine ⟨b, ?_, List.Sublist.refl _⟩
  change Memory.findBlock? ((⟨m.nextBlockId⟩,
    Block.make ⟨m.nextBlockId⟩ size alignment) :: m.blocks) id = some b
  rw [findBlock?_cons_ne]
  · exact hb
  · intro heq
    have hid : id.id = m.nextBlockId := by rw [← heq]
    exact Nat.lt_irrefl _ (hid ▸ hf id b hb)

/-- Freeing preserves rights monotonicity (the freed block keeps its
rights). -/
theorem RightsMono.free (m : Memory) (id : Core.BlockId) :
    RightsMono m (m.free id) := by
  intro id' b hb
  unfold Memory.free
  split
  · rename_i block hfind
    by_cases hid : id' = id
    · rw [hid] at hb ⊢
      have hbb : b = block := by
        unfold Memory.getBlock? at hb
        rw [hfind] at hb
        exact (Option.some.inj hb).symm
      rw [hbb]
      refine ⟨Block.freeBlock block, ?_, ?_⟩
      · rw [getBlock?_updateBlock_eq]
        rw [show m.getBlock? id = some block from hfind]
        rfl
      · rw [Block.freeBlock_rights]
        exact List.Sublist.refl _
    · exact ⟨b, (getBlock?_updateBlock_ne m id id' hid
        (Block.freeBlock block)).trans hb, List.Sublist.refl _⟩
  · exact ⟨b, hb, List.Sublist.refl _⟩

/-- Writing preserves rights monotonicity (a write keeps the block's
rights). -/
theorem RightsMono.writeByte (m : Memory) (id : Core.BlockId) (off : Nat)
    (byte : MemByte) : RightsMono m (m.writeByte id off byte) := by
  intro id' b hb
  unfold Memory.writeByte
  split
  · rename_i block hfind
    split
    · rename_i hcond
      by_cases hid : id' = id
      · rw [hid] at hb ⊢
        have hbb : b = block := by
          rw [hfind] at hb
          exact (Option.some.inj hb).symm
        rw [hbb]
        refine ⟨Block.write block off byte, ?_, ?_⟩
        · rw [getBlock?_updateBlock_eq, hfind]
          rfl
        · rw [Block.write_rights]
          exact List.Sublist.refl _
      · exact ⟨b, (getBlock?_updateBlock_ne m id id' hid
          (Block.write block off byte)).trans hb, List.Sublist.refl _⟩
    · exact ⟨b, hb, List.Sublist.refl _⟩
  · exact ⟨b, hb, List.Sublist.refl _⟩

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
                  exact ⟨IdsFresh_allocate m1 (Morph.Memory.layoutOf t).1 1 hf1,
                    RightsMono.trans hrm1
                      (allocate_rights m1 (Morph.Memory.layoutOf t).1 1 hf1)⟩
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

/-- **The multi-step invariant** (M12): a whole sequence of fragment
expressions keeps the cursor invariant and can only attenuate rights. -/
theorem evalStoreSeq_rights_mono (fuel : Nat) :
    ∀ (m : Memory) (ctx : Context) (es : List Expr),
      (∀ e ∈ es, RefStmts e) → IdsFresh m →
        ∀ vs m', evalStoreSeq fuel m ctx es = some (vs, m') →
          IdsFresh m' ∧ RightsMono m m' := by
  induction fuel with
  | zero =>
      intro m ctx es _ hf vs m' h
      cases es with
      | nil =>
          simp [evalStoreSeq] at h
          obtain ⟨rfl, rfl⟩ := h
          exact ⟨hf, RightsMono.refl m⟩
      | cons e es => simp [evalStoreSeq] at h
  | succ fuel ih =>
      intro m ctx es hs hf vs m' h
      cases es with
      | nil =>
          simp [evalStoreSeq] at h
          obtain ⟨rfl, rfl⟩ := h
          exact ⟨hf, RightsMono.refl m⟩
      | cons e es =>
          simp only [evalStoreSeq] at h
          obtain ⟨⟨v, m1⟩, h1, h2⟩ := bind_some_spec h
          obtain ⟨⟨vs', m2⟩, h2', h3⟩ := bind_some_spec h2
          simp only [Option.some.injEq] at h3
          have hm2 : m2 = m' := (Prod.mk.inj h3).2
          subst hm2
          obtain ⟨hf1, hr1⟩ :=
            evalStore_rights_mono fuel m ctx e
              (hs e (List.mem_cons_self ..)) hf v m1 h1
          obtain ⟨hf2, hr2⟩ :=
            ih m1 ctx es
              (fun e' he' => hs e' (List.mem_cons_of_mem _ he')) hf1 vs' m2 h2'
          exact ⟨hf2, RightsMono.trans hr1 hr2⟩

/-! ## OCap noninterference (ADR-041 step 3) -/

/-- The noninterference fragment: context reads are authority handed in by
the caller, but a literal can never carry a location (a raw location
literal would name a block with no authority behind it). -/
inductive RefStmtsNI : Expr → Prop where
  | bvar (n : Nat) : RefStmtsNI (.bvar n)
  | fvar (name : String) : RefStmtsNI (.fvar name)
  | lam (n : Nat) (body : Expr) : RefStmtsNI (.lam n body)
  | none_ : RefStmtsNI .none_
  | lit (v : Morph.Core.Value) (hv : ∀ id, v ≠ .loc id) : RefStmtsNI (.lit v)
  | refCreate (a : Expr) (cap : Morph.Core.Capability) (t : Morph.Core.Typ) :
      RefStmtsNI a → RefStmtsNI (.refCreate a cap t)
  | refLoad (a : Expr) : RefStmtsNI a → RefStmtsNI (.refLoad a)
  | refStore (a v : Expr) (t : Morph.Core.Typ) :
      RefStmtsNI a → RefStmtsNI v → RefStmtsNI (.refStore a v t)
  | refFree (a : Expr) : RefStmtsNI a → RefStmtsNI (.refFree a)
  | refCast (a : Expr) (cap : Morph.Core.Capability) :
      RefStmtsNI a → RefStmtsNI (.refCast a cap)

/-- The strict fragment is an instance of the NI fragment: a strict
program is one whose context is never consulted for authority, so the
noninterference theorem's context premises are vacuous for it and its
minted locations are the only ones it can name. -/
theorem RefStmtsStrict.toNI : ∀ {e : Expr}, RefStmtsStrict e → RefStmtsNI e
  | _, .lam n body => .lam n body
  | _, .none_ => .none_
  | _, .lit v hv => .lit v hv
  | _, .refCreate a cap t ha => .refCreate a cap t ha.toNI
  | _, .refLoad a ha => .refLoad a ha.toNI
  | _, .refStore a v t ha hv => .refStore a v t ha.toNI hv.toNI
  | _, .refFree a ha => .refFree a ha.toNI
  | _, .refCast a cap ha => .refCast a cap ha.toNI


/-- Agreement of two stores on a set of block ids. -/
def AgreeOn (A : Core.BlockId → Prop) (m1 m2 : Memory) : Prop :=
  ∀ id, A id → m1.getBlock? id = m2.getBlock? id

/-- Agreement is reflexive. -/
theorem AgreeOn.refl (A : Core.BlockId → Prop) (m : Memory) : AgreeOn A m m :=
  fun _ _ => rfl

/-- Agreement is symmetric. -/
theorem AgreeOn.symm {A : Core.BlockId → Prop} {m1 m2 : Memory}
    (h : AgreeOn A m1 m2) : AgreeOn A m2 m1 :=
  fun id hid => (h id hid).symm

/-- Agreement is transitive. -/
theorem AgreeOn.trans {A : Core.BlockId → Prop} {m1 m2 m3 : Memory}
    (h12 : AgreeOn A m1 m2) (h23 : AgreeOn A m2 m3) : AgreeOn A m1 m3 :=
  fun id hid => (h12 id hid).trans (h23 id hid)

/-- Agreement on a larger set implies agreement on a smaller one. -/
theorem AgreeOn.mono {A B : Core.BlockId → Prop} {m1 m2 : Memory}
    (hsub : ∀ id, B id → A id) (h : AgreeOn A m1 m2) : AgreeOn B m1 m2 :=
  fun id hid => h id (hsub id hid)

/-- Agreement gives the lookup equality at any agreed id. -/
theorem AgreeOn.getBlock? {A : Core.BlockId → Prop} {m1 m2 : Memory}
    (h : AgreeOn A m1 m2) {id : Core.BlockId} (hid : A id) :
    m1.getBlock? id = m2.getBlock? id :=
  h id hid

/-- The OCap observation relation: the stores agree wherever the program
could look — at and above the initial cursor (all that a strict program
can name) and on the attacker's blocks. -/
def OCapBisim (next0 : Nat) (S : Core.BlockId → Prop) (m1 m2 : Memory) : Prop :=
  m1.nextBlockId = m2.nextBlockId ∧
  next0 ≤ m1.nextBlockId ∧
  AgreeOn (fun id => next0 ≤ id.id ∨ S id) m1 m2

/-- A block of `S` is never the minted id. -/
theorem ne_of_S_of_minted {S : Core.BlockId → Prop} {next0 : Nat}
    (hS : ∀ id, S id → id.id < next0) {id t : Core.BlockId} (hid : S id)
    (ht : next0 ≤ t.id) : id ≠ t := by
  intro h
  rw [h] at hid
  exact absurd (hS _ hid) (Nat.not_lt.mpr ht)

/-- Agreement on `S` at fresh cursors gives the observation relation at
the cursor: nothing exists at or above it, so the two stores agree there
trivially. -/
theorem OCapBisim.of_agree {S : Core.BlockId → Prop} {m1 m2 : Memory}
    (h1 : IdsFresh m1) (h2 : IdsFresh m2)
    (hnext : m1.nextBlockId = m2.nextBlockId) (hagree : AgreeOn S m1 m2) :
    OCapBisim m1.nextBlockId S m1 m2 := by
  refine ⟨hnext, Nat.le_refl _, ?_⟩
  intro id hidA
  rcases hidA with hid | hid
  · have hz1 : m1.getBlock? id = none := by
      cases hb1 : m1.getBlock? id with
      | none => rfl
      | some b => exact absurd (h1 id b hb1) (Nat.not_lt.mpr hid)
    have hz2 : m2.getBlock? id = none := by
      cases hb2 : m2.getBlock? id with
      | none => rfl
      | some b => exact absurd (h2 id b hb2) (Nat.not_lt.mpr (by rw [← hnext]; exact hid))
    rw [hz1, hz2]
  · exact hagree id hid

/-- The read agrees whenever the block does. -/
theorem readByte_agree {m1 m2 : Memory} {id : Core.BlockId} {off : Nat}
    (h : m1.getBlock? id = m2.getBlock? id) :
    m1.readByte id off = m2.readByte id off := by
  unfold Memory.readByte
  rw [h]

/-- The written store's view at its own id. -/
theorem writeByte_getBlock?_self (m : Memory) (id : Core.BlockId) (off : Nat)
    (byte : MemByte) :
    (m.writeByte id off byte).getBlock? id =
      (m.getBlock? id).map (fun b =>
        if b.isAllocated && b.canWrite && off < b.size then Block.write b off byte else b) := by
  unfold Memory.writeByte
  split
  · rename_i block hfind
    split
    · rename_i hcond
      rw [getBlock?_updateBlock_eq, hfind]
      show some (Block.write block off byte) =
        some (if block.isAllocated && block.canWrite && off < block.size then
          Block.write block off byte else block)
      rw [if_pos hcond]
    · rename_i hcond
      rw [show m.getBlock? id = some block from hfind]
      show some block =
        some (if block.isAllocated && block.canWrite && off < block.size then
          Block.write block off byte else block)
      rw [if_neg hcond]
  · rename_i hfind
    rw [show m.getBlock? id = none from hfind]
    rfl

/-- The written store's view elsewhere. -/
theorem writeByte_getBlock?_ne (m : Memory) {id id' : Core.BlockId}
    (h : id' ≠ id) (off : Nat) (byte : MemByte) :
    (m.writeByte id off byte).getBlock? id' = m.getBlock? id' := by
  unfold Memory.writeByte
  split
  · rename_i block hfind
    split
    · rw [getBlock?_updateBlock_ne _ _ _ h]
    · rfl
  · rfl

/-- The freed store's view at its own id. -/
theorem free_getBlock?_self (m : Memory) (id : Core.BlockId) :
    (m.free id).getBlock? id = (m.getBlock? id).map Block.freeBlock := by
  unfold Memory.free
  split
  · rename_i block hfind
    rw [getBlock?_updateBlock_eq]
    rw [show m.getBlock? id = some block from hfind]
    rfl
  · rename_i hfind
    rw [show m.getBlock? id = none from hfind]
    rfl

/-- The freed store's view elsewhere. -/
theorem free_getBlock?_ne (m : Memory) {id id' : Core.BlockId} (h : id' ≠ id) :
    (m.free id).getBlock? id' = m.getBlock? id' := by
  unfold Memory.free
  split
  · rw [getBlock?_updateBlock_ne _ _ _ h]
  · rfl

/-- The cast's view at its own location. -/
theorem castAt_getBlock?_self {av : Expr} {m : Memory} {cap : Morph.Core.Capability}
    {v : Expr} {m' : Memory} (hcast : castAt av m cap = some (v, m')) {id : Nat}
    (hav : av = .lit (.loc id)) :
    m'.getBlock? ⟨id⟩ =
      (m.getBlock? ⟨id⟩).map (fun b => ({ b with rights := [cap] } : Block)) := by
  subst hav
  unfold castAt at hcast
  dsimp only at hcast
  split at hcast
  · rename_i b hb
    split at hcast
    · rename_i hcont
      injection hcast with h1
      injection h1 with h2 h3
      rw [← h3, getBlock?_updateBlock_eq, hb]
      rfl
    · rename_i hcont
      simp at hcast
  · simp at hcast

/-- The cast's view elsewhere. -/
theorem castAt_getBlock?_ne {av : Expr} {m : Memory} {cap : Morph.Core.Capability}
    {v : Expr} {m' : Memory} (hcast : castAt av m cap = some (v, m')) {id : Nat}
    (hav : av = .lit (.loc id)) {id' : Core.BlockId} (hne : id' ≠ ⟨id⟩) :
    m'.getBlock? id' = m.getBlock? id' := by
  subst hav
  unfold castAt at hcast
  dsimp only at hcast
  split at hcast
  · rename_i b hb
    split at hcast
    · rename_i hcont
      injection hcast with h1
      injection h1 with h2 h3
      rw [← h3, getBlock?_updateBlock_ne _ _ _ hne]
    · rename_i hcont
      simp at hcast
  · simp at hcast

/-- Allocation keeps the observation relation. -/
theorem OCapBisim.allocate {next0 : Nat} {S : Core.BlockId → Prop} {m1 m2 : Memory}
    (h : OCapBisim next0 S m1 m2) (size alignment : Nat) :
    OCapBisim next0 S (m1.allocate size alignment).1 (m2.allocate size alignment).1 := by
  obtain ⟨hnext, hge, hag⟩ := h
  refine ⟨?_, ?_, ?_⟩
  · show m1.nextBlockId + 1 = m2.nextBlockId + 1
    rw [hnext]
  · show next0 ≤ m1.nextBlockId + 1
    exact Nat.le_trans hge (Nat.le_succ _)
  · intro id hidA
    show Memory.findBlock? ((⟨m1.nextBlockId⟩, Block.make ⟨m1.nextBlockId⟩ size alignment) ::
        m1.blocks) id =
      Memory.findBlock? ((⟨m2.nextBlockId⟩, Block.make ⟨m2.nextBlockId⟩ size alignment) ::
        m2.blocks) id
    by_cases hh : id = ⟨m1.nextBlockId⟩
    · subst hh
      rw [hnext]
      rw [findBlock?_cons_self, findBlock?_cons_self]
    · rw [findBlock?_cons_ne (id := id) (Ne.symm hh)]
      rw [← hnext]
      rw [findBlock?_cons_ne (id := id) (Ne.symm hh)]
      exact hag id hidA

/-- Writing keeps the observation relation (at a minted id). -/
theorem OCapBisim.writeByte {next0 : Nat} {S : Core.BlockId → Prop} {m1 m2 : Memory}
    (h : OCapBisim next0 S m1 m2) {id : Core.BlockId} (hid : next0 ≤ id.id ∨ S id)
    (off : Nat) (byte : MemByte) :
    OCapBisim next0 S (m1.writeByte id off byte) (m2.writeByte id off byte) := by
  obtain ⟨hnext, hge, hag⟩ := h
  have hagid : m1.getBlock? id = m2.getBlock? id := hag id hid
  have e1 : (m1.writeByte id off byte).nextBlockId = m1.nextBlockId := by
    unfold Memory.writeByte
    split
    · split <;> rfl
    · rfl
  have e2 : (m2.writeByte id off byte).nextBlockId = m2.nextBlockId := by
    unfold Memory.writeByte
    split
    · split <;> rfl
    · rfl
  refine ⟨?_, ?_, ?_⟩
  · rw [e1, e2, hnext]
  · rw [e1]
    exact hge
  · intro id' hidA
    by_cases heq : id' = id
    · subst heq
      rw [writeByte_getBlock?_self, writeByte_getBlock?_self, hagid]
    · rw [writeByte_getBlock?_ne _ heq, writeByte_getBlock?_ne _ heq]
      exact hag id' hidA

/-- Freeing keeps the observation relation (at a minted id). -/
theorem OCapBisim.free {next0 : Nat} {S : Core.BlockId → Prop} {m1 m2 : Memory}
    (h : OCapBisim next0 S m1 m2) {id : Core.BlockId} (hid : next0 ≤ id.id ∨ S id) :
    OCapBisim next0 S (m1.free id) (m2.free id) := by
  obtain ⟨hnext, hge, hag⟩ := h
  have hagid : m1.getBlock? id = m2.getBlock? id := hag id hid
  have e1 : (m1.free id).nextBlockId = m1.nextBlockId := by
    unfold Memory.free
    split <;> rfl
  have e2 : (m2.free id).nextBlockId = m2.nextBlockId := by
    unfold Memory.free
    split <;> rfl
  refine ⟨?_, ?_, ?_⟩
  · rw [e1, e2, hnext]
  · rw [e1]
    exact hge
  · intro id' hidA
    by_cases heq : id' = id
    · subst heq
      rw [free_getBlock?_self, free_getBlock?_self, hagid]
    · rw [free_getBlock?_ne _ heq, free_getBlock?_ne _ heq]
      exact hag id' hidA

/-- A cast at a missing block refuses. -/
theorem castAt_eq_none_of_getBlock?_none {av : Expr} {m : Memory}
    {cap : Morph.Core.Capability} {id : Nat} (hav : av = .lit (.loc id))
    (h : m.getBlock? ⟨id⟩ = none) : castAt av m cap = none := by
  subst hav
  unfold castAt
  dsimp only
  rw [h]

/-- A cast to an unheld capability refuses. -/
theorem castAt_eq_none_of_contains_false {av : Expr} {m : Memory}
    {cap : Morph.Core.Capability} {id : Nat} {b : Block}
    (hav : av = .lit (.loc id)) (hb : m.getBlock? ⟨id⟩ = some b)
    (hc : b.rights.contains cap = false) : castAt av m cap = none := by
  subst hav
  unfold castAt
  dsimp only
  rw [hb]
  dsimp only
  rw [hc]
  simp

/-- The cast keeps the observation relation (its location is minted). -/
theorem OCapBisim.castAt_step {next0 : Nat} {S : Core.BlockId → Prop} {m1 m2 : Memory}
    (h : OCapBisim next0 S m1 m2) {av : Expr} {cap : Morph.Core.Capability}
    (hloc : ∀ id, av = .lit (.loc id) → next0 ≤ id ∨ S ⟨id⟩) :
    ∀ v m1', castAt av m1 cap = some (v, m1') →
      ∃ m2', castAt av m2 cap = some (v, m2') ∧ OCapBisim next0 S m1' m2' := by
  obtain ⟨hnext, hge, hag⟩ := h
  intro v m1' hcast1
  cases hav : av with
  | lit val =>
      cases val with
      | loc id =>
          have hid : next0 ≤ id ∨ S ⟨id⟩ := hloc id (by rw [hav])
          have hagid : m1.getBlock? ⟨id⟩ = m2.getBlock? ⟨id⟩ := hag _ hid
          have hv : v = .lit (.loc id) := by
            have hva : v = av := (castAt_spec hcast1).1
            rw [hva, hav]
          subst hv
          have h1 := castAt_getBlock?_self hcast1 (id := id) hav
          rw [hagid] at h1
          cases hz : m2.getBlock? ⟨id⟩ with
          | none =>
              have hnone : m1.getBlock? ⟨id⟩ = none := by rw [hagid, hz]
              rw [castAt_eq_none_of_getBlock?_none hav hnone] at hcast1
              cases hcast1
          | some b2 =>
              rw [hz] at h1
              cases hc : b2.rights.contains cap with
              | false =>
                  have hb1 : m1.getBlock? ⟨id⟩ = some b2 := by rw [hagid, hz]
                  rw [castAt_eq_none_of_contains_false hav hb1 hc] at hcast1
                  cases hcast1
              | true =>
                  have hcast2 : castAt (.lit (.loc id)) m2 cap = some (.lit (.loc id),
                      { m2 with blocks := (Memory.updateBlock m2.blocks ⟨id⟩
                        ({ b2 with rights := [cap] } : Block)) }) := by
                    unfold castAt
                    dsimp only
                    rw [hz]
                    dsimp only
                    rw [hc]
                    simp
                  refine ⟨_, hcast2, ?_, ?_, ?_⟩
                  · obtain ⟨-, hm1⟩ := castAt_spec hcast1
                    rcases hm1 with rfl | ⟨id0, b0, hav0, hb0, hcont, rfl⟩ <;> exact hnext
                  · obtain ⟨-, hm1⟩ := castAt_spec hcast1
                    rcases hm1 with rfl | ⟨id0, b0, hav0, hb0, hcont, rfl⟩ <;> exact hge
                  · intro id' hidA
                    by_cases heq : id' = ⟨id⟩
                    · subst heq
                      rw [h1, getBlock?_updateBlock_eq, hz]
                      rfl
                    · obtain ⟨-, hm1⟩ := castAt_spec hcast1
                      rcases hm1 with rfl | ⟨id0, b0, hav0, hb0, hcont, rfl⟩
                      · rw [getBlock?_updateBlock_ne _ _ _ heq]
                        exact hag id' hidA
                      · have hid0 : id0 = id := by
                          rw [hav] at hav0
                          injection hav0 with hv0
                          injection hv0 with hid
                          exact hid.symm
                        subst hid0
                        rw [getBlock?_updateBlock_ne _ _ _ heq,
                          getBlock?_updateBlock_ne _ _ _ heq]
                        exact hag id' hidA
      | _ =>
          obtain ⟨hm, hdisj⟩ := castAt_spec hcast1
          have hnone : ∀ id, av ≠ .lit (.loc id) := by
            intro id hc
            rw [hav] at hc
            cases hc
          refine ⟨m2, ?_, ?_⟩
          · unfold castAt
            rw [hm, hav]
          · rcases hdisj with hm' | ⟨id, b, hav', -, -, -⟩
            · rw [hm']
              exact ⟨hnext, hge, hag⟩
            · exact absurd hav' (hnone id)
  | _ =>
      obtain ⟨hm, hdisj⟩ := castAt_spec hcast1
      have hnone : ∀ id, av ≠ .lit (.loc id) := by
        intro id hc
        rw [hav] at hc
        cases hc
      refine ⟨m2, ?_, ?_⟩
      · unfold castAt
        rw [hm, hav]
      · rcases hdisj with hm' | ⟨id, b, hav', -, -, -⟩
        · rw [hm']
          exact ⟨hnext, hge, hag⟩
        · exact absurd hav' (hnone id)

/-- **OCap noninterference, the bisimulation** (ADR-041 step 3): a
program can only name what it mints itself (at ids from the initial
cursor upward) or what the context hands it (the attacker's blocks). Two
stores that agree on the attacker's blocks and start at the same cursor
therefore return the same value and stay in the relation; every returned
location is minted or an attacker block. -/
theorem evalStore_ocap_ni_aux (next0 : Nat) (S : Core.BlockId → Prop)
    (_hS : ∀ id, S id → id.id < next0) (fuel : Nat) :
    ∀ (m1 m2 : Memory) (ctx : Context) (e : Expr), RefStmtsNI e →
      (∀ (n : Nat) (val : Expr), ctx.getBv? n = some val →
        ∀ id, val = .lit (.loc id) → S ⟨id⟩) →
      (∀ (name : String) (val : Expr), ctx.getFv? name = some val →
        ∀ id, val = .lit (.loc id) → S ⟨id⟩) →
      OCapBisim next0 S m1 m2 → ∀ v1 m1' v2 m2',
        evalStore fuel m1 ctx e = some (v1, m1') →
        evalStore fuel m2 ctx e = some (v2, m2') →
        v1 = v2 ∧ OCapBisim next0 S m1' m2' ∧
          (∀ id, v1 = .lit (.loc id) → next0 ≤ id ∨ S ⟨id⟩) := by
  induction fuel with
  | zero =>
      intro m1 m2 ctx e hs hbv hfv hb v1 m1' v2 m2' he1 he2
      simp [evalStore] at he1
  | succ fuel ih =>
      intro m1 m2 ctx e hs hbv hfv hb v1 m1' v2 m2' he1 he2
      cases hs with
      | bvar n =>
          cases hv : ctx.getBv? n with
          | none => simp [evalStore, hv] at he1
          | some val =>
              simp [evalStore, hv] at he1 he2
              obtain ⟨rfl, rfl⟩ := he1
              obtain ⟨rfl, rfl⟩ := he2
              exact ⟨rfl, hb, fun id hid => Or.inr (hbv n val hv id hid)⟩
      | fvar name =>
          cases hv : ctx.getFv? name with
          | none => simp [evalStore, hv] at he1
          | some val =>
              simp [evalStore, hv] at he1 he2
              obtain ⟨rfl, rfl⟩ := he1
              obtain ⟨rfl, rfl⟩ := he2
              exact ⟨rfl, hb, fun id hid => Or.inr (hfv name val hv id hid)⟩
      | lam n body =>
          simp [evalStore] at he1
          obtain ⟨rfl, rfl⟩ := he1
          simp [evalStore] at he2
          obtain ⟨rfl, rfl⟩ := he2
          exact ⟨rfl, hb, fun id hid => by cases hid⟩
      | none_ =>
          simp [evalStore] at he1
          obtain ⟨rfl, rfl⟩ := he1
          simp [evalStore] at he2
          obtain ⟨rfl, rfl⟩ := he2
          exact ⟨rfl, hb, fun id hid => absurd hid (lit_none_ne_loc id)⟩
      | lit val hv =>
          simp [evalStore] at he1
          obtain ⟨rfl, rfl⟩ := he1
          simp [evalStore] at he2
          obtain ⟨rfl, rfl⟩ := he2
          exact ⟨rfl, hb, fun id hid => by
            have h2 : val = .loc id := by injection hid
            exact absurd h2 (hv id)⟩
      | refCreate a cap t ha =>
          unfold evalStore at he1 he2
          cases h1 : evalStore fuel m1 ctx a with
          | none => simp [h1] at he1
          | some avm1 =>
              obtain ⟨av1, m1a⟩ := avm1
              cases h2 : evalStore fuel m2 ctx a with
              | none => simp [h2] at he2
              | some avm2 =>
                  obtain ⟨av2, m2a⟩ := avm2
                  obtain ⟨hvag, hbab, hloc⟩ := ih m1 m2 ctx a ha hbv hfv hb av1 m1a av2 m2a h1 h2
                  subst hvag
                  cases av1 with
                  | lit val =>
                      simp [h1] at he1
                      obtain ⟨rfl, rfl⟩ := he1
                      simp [h2] at he2
                      obtain ⟨rfl, rfl⟩ := he2
                      refine ⟨?_, OCapBisim.allocate hbab (Memory.layoutOf t).1 1, ?_⟩
                      · show Expr.lit (Core.Value.loc m1a.nextBlockId) =
                          Expr.lit (Core.Value.loc m2a.nextBlockId)
                        rw [hbab.1]
                      · intro id hid
                        injection hid with h3
                        injection h3 with h4
                        rw [← h4]
                        exact Or.inl hbab.2.1
                  | _ => simp [h1] at he1
      | refLoad a ha =>
          unfold evalStore at he1 he2
          cases h1 : evalStore fuel m1 ctx a with
          | none => simp [h1] at he1
          | some avm1 =>
              obtain ⟨av1, m1a⟩ := avm1
              cases h2 : evalStore fuel m2 ctx a with
              | none => simp [h2] at he2
              | some avm2 =>
                  obtain ⟨av2, m2a⟩ := avm2
                  obtain ⟨hvag, hbab, hloc⟩ := ih m1 m2 ctx a ha hbv hfv hb av1 m1a av2 m2a h1 h2
                  subst hvag
                  cases av1 with
                  | lit val =>
                      cases val with
                      | loc id =>
                          simp [h1] at he1
                          simp [h2] at he2
                          have hrb := readByte_agree (off := 0) (hbab.2.2 ⟨id⟩ (hloc id rfl))
                          rw [← hrb] at he2
                          cases hz : m1a.readByte ⟨id⟩ 0 with
                          | none => simp [hz] at he1
                          | some byte =>
                              simp [hz] at he1 he2
                              obtain ⟨rfl, rfl⟩ := he1
                              obtain ⟨rfl, rfl⟩ := he2
                              exact ⟨rfl, hbab, fun id hid => absurd hid (lit_int_ne_loc _ id)⟩
                      | _ => simp [h1] at he1
                  | _ => simp [h1] at he1
      | refStore a v0 t ha hv0 =>
          unfold evalStore at he1 he2
          cases h1 : evalStore fuel m1 ctx a with
          | none => simp [h1] at he1
          | some avm1 =>
              obtain ⟨av1, m1a⟩ := avm1
              cases h2 : evalStore fuel m2 ctx a with
              | none => simp [h2] at he2
              | some avm2 =>
                  obtain ⟨av2, m2a⟩ := avm2
                  obtain ⟨hvag, hbab, hloc⟩ := ih m1 m2 ctx a ha hbv hfv hb av1 m1a av2 m2a h1 h2
                  subst hvag
                  cases h3 : evalStore fuel m1a ctx v0 with
                  | none => simp [h1, h3] at he1
                  | some vvm2 =>
                      obtain ⟨vv1, m1b⟩ := vvm2
                      cases h4 : evalStore fuel m2a ctx v0 with
                      | none => simp [h2, h4] at he2
                      | some vvm2' =>
                          obtain ⟨vv2, m2b⟩ := vvm2'
                          obtain ⟨hvvg, hbb, -⟩ := ih m1a m2a ctx v0 hv0 hbv hfv hbab vv1 m1b vv2 m2b h3 h4
                          subst hvvg
                          cases av1 with
                          | lit val =>
                              cases val with
                              | loc id =>
                                  cases vv1 with
                                  | lit val2 =>
                                      simp [h1, h3] at he1
                                      obtain ⟨rfl, rfl⟩ := he1
                                      simp [h2, h4] at he2
                                      obtain ⟨rfl, rfl⟩ := he2
                                      exact ⟨rfl, OCapBisim.writeByte hbb (hloc id rfl) 0 _,
                                        fun id hid => absurd hid (lit_unit_ne_loc id)⟩
                                  | _ => simp [h1, h3] at he1
                              | _ => simp [h1, h3] at he1
                          | _ => simp [h1, h3] at he1
      | refFree a ha =>
          unfold evalStore at he1 he2
          cases h1 : evalStore fuel m1 ctx a with
          | none => simp [h1] at he1
          | some avm1 =>
              obtain ⟨av1, m1a⟩ := avm1
              cases h2 : evalStore fuel m2 ctx a with
              | none => simp [h2] at he2
              | some avm2 =>
                  obtain ⟨av2, m2a⟩ := avm2
                  obtain ⟨hvag, hbab, hloc⟩ := ih m1 m2 ctx a ha hbv hfv hb av1 m1a av2 m2a h1 h2
                  subst hvag
                  cases av1 with
                  | lit val =>
                      cases val with
                      | loc id =>
                          simp [h1] at he1
                          obtain ⟨rfl, rfl⟩ := he1
                          simp [h2] at he2
                          obtain ⟨rfl, rfl⟩ := he2
                          exact ⟨rfl, OCapBisim.free hbab (hloc id rfl),
                            fun id hid => absurd hid (lit_unit_ne_loc id)⟩
                      | _ => simp [h1] at he1
                  | _ => simp [h1] at he1
      | refCast a cap ha =>
          obtain ⟨av1, m1a, hsub1, hcast1⟩ := refCast_spec fuel m1 ctx a cap v1 m1' he1
          obtain ⟨av2, m2a, hsub2, hcast2⟩ := refCast_spec fuel m2 ctx a cap v2 m2' he2
          obtain ⟨hvag, hbab, hloc⟩ := ih m1 m2 ctx a ha hbv hfv hb av1 m1a av2 m2a hsub1 hsub2
          rw [← hvag] at hcast2
          obtain ⟨hv1, -⟩ := castAt_spec hcast1
          subst hv1
          obtain ⟨m2'', hcast2', hbis⟩ := OCapBisim.castAt_step hbab hloc v1 m1' hcast1
          rw [hcast2'] at hcast2
          injection hcast2 with hpair
          injection hpair with hv2 hm2
          subst hv2
          subst hm2
          exact ⟨rfl, hbis, hloc⟩
/-- **OCap noninterference** (ADR-041 step 3): a program has no ambient
authority — it can only name blocks it mints itself (at ids from the
initial cursor upward) or blocks the context hands it. If every location a
context value can be is an attacker block, then two stores that agree on
the attacker's blocks and start at the same cursor return the same value,
and the attacker's blocks are untouched afterwards. -/
theorem evalStore_ocap_ni (fuel : Nat) (S : Core.BlockId → Prop)
    (m1 m2 : Memory) (ctx : Context) (e : Expr) (hs : RefStmtsNI e)
    (h1 : IdsFresh m1) (h2 : IdsFresh m2) (hnext : m1.nextBlockId = m2.nextBlockId)
    (hS : ∀ id, S id → id.id < m1.nextBlockId)
    (hbv : ∀ (n : Nat) (val : Expr), ctx.getBv? n = some val →
      ∀ id, val = .lit (.loc id) → S ⟨id⟩)
    (hfv : ∀ (name : String) (val : Expr), ctx.getFv? name = some val →
      ∀ id, val = .lit (.loc id) → S ⟨id⟩)
    (hagree : AgreeOn S m1 m2)
    (v1 m1' v2 m2') (he1 : evalStore fuel m1 ctx e = some (v1, m1'))
    (he2 : evalStore fuel m2 ctx e = some (v2, m2')) :
    v1 = v2 ∧ AgreeOn S m1' m2' := by
  have hb := OCapBisim.of_agree h1 h2 hnext hagree
  obtain ⟨hv, hb', -⟩ := evalStore_ocap_ni_aux m1.nextBlockId S hS fuel
    m1 m2 ctx e hs hbv hfv hb v1 m1' v2 m2' he1 he2
  exact ⟨hv, fun id hid => hb'.2.2 id (Or.inr hid)⟩

/-- **Go-live** (M14): for a closed strict program every context premise of
the noninterference theorem is vacuous (the empty context hands out no
authority), so it applies to any attacker set below the cursor — and the
minting bound attributes every returned location to the minting side (at or
above the initial cursor) or to the attacker set. -/
theorem evalStore_ocap_ni_strict (fuel : Nat) (S : Core.BlockId → Prop)
    (m1 m2 : Memory) (e : Expr) (hs : RefStmtsStrict e)
    (h1 : IdsFresh m1) (h2 : IdsFresh m2)
    (hnext : m1.nextBlockId = m2.nextBlockId)
    (hS : ∀ id, S id → id.id < m1.nextBlockId)
    (hagree : AgreeOn S m1 m2)
    (v1 m1' v2 m2') (he1 : evalStore fuel m1 Context.empty e = some (v1, m1'))
    (he2 : evalStore fuel m2 Context.empty e = some (v2, m2')) :
    v1 = v2 ∧ AgreeOn S m1' m2' ∧
      (∀ id, v1 = .lit (.loc id) → m1.nextBlockId ≤ id ∨ S ⟨id⟩) := by
  have hb := OCapBisim.of_agree h1 h2 hnext hagree
  obtain ⟨hv, hb', hloc⟩ := evalStore_ocap_ni_aux m1.nextBlockId S hS fuel
    m1 m2 Context.empty e hs.toNI
    (fun n val hv => by
      have hz : Context.empty.getBv? n = none := rfl
      rw [hz] at hv
      cases hv)
    (fun name val hv => by
      have hz : Context.empty.getFv? name = none := rfl
      rw [hz] at hv
      cases hv)
    hb v1 m1' v2 m2' he1 he2
  exact ⟨hv, fun id hid => hb'.2.2 id (Or.inr hid), hloc⟩

/-! ## The frame lemma's pins (the store-free differential)

Each pins `evalStore` to the pure evaluator with the store threaded
unchanged — the bridge's regression tests, one per pure arm shape. -/

example : evalStore 1 Memory.empty Context.empty (.lit (.int 3)) =
    (Morph.Executable.evalWithFuel 1 Context.empty (.lit (.int 3))).map
      (·, Memory.empty) :=
  evalStore_frame 1 Memory.empty Context.empty _ rfl

example : evalStore 3 Memory.empty Context.empty
    (.binop .add (.lit (.int 1)) (.lit (.int 2))) =
    (Morph.Executable.evalWithFuel 3 Context.empty
      (.binop .add (.lit (.int 1)) (.lit (.int 2)))).map (·, Memory.empty) :=
  evalStore_frame 3 Memory.empty Context.empty _ rfl

example : evalStore 3 Memory.empty Context.empty
    (.ifThenElse (.lit (.bool true)) (.lit (.int 1)) (.lit (.int 2))) =
    (Morph.Executable.evalWithFuel 3 Context.empty
      (.ifThenElse (.lit (.bool true)) (.lit (.int 1)) (.lit (.int 2)))).map
      (·, Memory.empty) :=
  evalStore_frame 3 Memory.empty Context.empty _ rfl

example : evalStore 3 Memory.empty Context.empty
    (.let_ (.lit (.int 1)) (.binop .mul (.bvar 0) (.lit (.int 2)))) =
    (Morph.Executable.evalWithFuel 3 Context.empty
      (.let_ (.lit (.int 1)) (.binop .mul (.bvar 0) (.lit (.int 2))))).map
      (·, Memory.empty) :=
  evalStore_frame 3 Memory.empty Context.empty _ rfl

/-! ## The executable pins -/

/-- A cast to a held capability attenuates the block's rights to exactly
it. -/
example : (evalStore 3 Memory.empty Context.empty
    (.refCast (.refCreate (.lit (.int 0)) .iso .intType) .val)).map
    (fun r => r.2.getBlock? ⟨0⟩ |>.map (·.rights)) =
    some (some [.val]) := by native_decide

/-- The attenuation chain: after narrowing to `val`, the `iso` cast
refuses — rights never re-widen. -/
example : (evalStore 5 Memory.empty Context.empty
    (.refCast (.refCast (.refCreate (.lit (.int 0)) .iso .intType) .val)
      .iso)).isNone = true := by native_decide


/-- Creating a reference allocates a fresh block and yields its location. -/
example : (evalStore 2 Memory.empty Context.empty
    (.refCreate (.lit (.int 0)) .iso .intType)).map Prod.fst =
    some (.lit (.loc 0)) := by simp [evalStore] <;> rfl

/-- Storing then reading the byte back: the store cell roundtrips. -/
example : (evalStore 4 Memory.empty Context.empty
    (.refStore (.refCreate (.lit (.int 0)) .iso .intType)
      (.lit (.int 7)) .intType)).map
    (fun r => (r.2.readByte ⟨0⟩ 0)) = some (some (MemByte.value 7)) := by
  simp [evalStore] <;> rfl

/-- Freeing marks the block freed. -/
example : (evalStore 3 Memory.empty Context.empty
    (.refFree (.refCreate (.lit (.int 0)) .iso .intType))).map
    (fun r => r.2.getBlock? ⟨0⟩ |>.map (·.isAllocated)) =
    some (some false) := by native_decide

end Morph.StoreEval
