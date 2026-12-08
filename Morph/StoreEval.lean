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
and store verbatim — it re-tags, it never moves. -/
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

/-! ## The executable pins -/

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
