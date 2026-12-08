# ADR-037: The Store Authority — `Memory.lean` Owns the Store

## Status

**Accepted provisionally** (2026-12-08, rule-2 dated call: the
maintainer deadline 2026-12-20; on silence the recommended default
proceeds as the working decision — the D-8/D-9 precedent). Revisable by
a later maintainer call; a switch back to `Runtime.Heap` as the
authority costs the ref-arm slices, not the D3 invariant proofs.

## Context

Three memory models exist in the tree, and `docs/STAGED-SCOPE.md` §7
asks which is authoritative:

1. **`Morph/Memory.lean`** (442 lines): the block model with byte-level
   `MemByte` (defined/poison), allocation states, bounds and alignment
   checks, `allocate`/`free`/`read`/`write`. The richest model.
2. **`Morph/Runtime.lean`'s `Heap`** (`List (BlockId × HeapBlock)`,
   `HeapBlock = { size, alive, data : ByteArray }`) with
   `heapAlloc`/`heapFree`. What `stepActor` threads today (unchanged
   through every actor fragment so far).
3. **`Morph/Specs/MemoryModel`**: the proved-apart spec model
   (36 lemmas in Lemmas.lean) that touches neither of the above.

The evaluator's `ref*` arms are placeholders (`some (.lit (.loc 0))`,
unit) precisely because no authority was declared: the arms cannot be
defined against three models. Every remaining Stage D proof item (D1,
D2, the D5 OCap side) quantifies over the store, so this is the
critical-path decision.

## Decision

**`Memory.lean` is the authoritative store.**

- The evaluator's `refCreate`/`refLoad`/`refStore`/`refFree`/`refCast`
  arms are defined against `Memory` (values carry `Memory` block
  references; `allocate` mints the ids; `read`/`write` respect bounds,
  alignment, and poison; `free` marks the block).
- **`Runtime.Heap` becomes a legacy view.** `stepActor` keeps its
  `Heap`-threaded signature until the actor fragment grows
  memory-touching states (none of the current fragment members touch
  the heap; the threading is preserved-unchanged). The bridge is one
  agreement relation `HeapView (h : Heap) (m : Memory) : Prop` that
  the migration maintains.
- **`Specs/MemoryModel` is classified per lemma, not by blanket
  verdict**: each of its 36 lemmas is either (a) bridged to a
  `Memory.lean` fact via `HeapView`-style translation, or (b) marked
  superseded in its module header with the `Memory.lean` counterpart
  named. The classification lands as a ledger item; no lemma is
  deleted without its classification.

## Why this model

1. **It is the one the proofs need.** D1's `HeapSafe` predicate, D2's
   borrow–heap agreement, and the OCap noninterference all quantify
   over allocation, aliasing, and byte-level state — only `Memory`
   has the vocabulary. Deciding for either other model would force
   those proofs to be re-founded later.
2. **The migration is incremental by the fragment gate** (Stage C's
   lesson): the evaluator's ref arms migrate one constructor at a
   time; each lands with its differential pin and its preservation
   slice. The `Heap` threading does not break in the meantime.
3. **Two models plus one agreement lemma** beats three models, and
   beats an immediate forced rewrite: the agreement relation is small
   (`Heap` is the alloc/free view of `Memory`'s blocks) and it is the
   thing that lets the 36 spec lemmas keep their meaning.
4. **Not claiming the machine**: `Memory` is still a model; the
   agreement relation is the honest statement of where the models
   meet, not a claim that either is the hardware.

## Consequences

- The next slice: `HeapView` defined, `heapAlloc`/`heapFree` bridged
  (`heapAlloc_view`, `heapFree_view`), and the `Specs/MemoryModel`
  classification ledger.
- D1 (`HeapSafe` fragment + preservation) is stated over `Memory`
  after the bridge.
- D2 (`WFBorrow κ → HeapSafe m`) consumes the bridge: the borrow
  model's pointers are `Memory` block references.
- The evaluator's ref arms become real in the same migration; each arm
  lands with its differential pin.
- `stepActor`'s `Heap` threading is untouched this slice (the actor
  fragment has no memory-touching members yet).
