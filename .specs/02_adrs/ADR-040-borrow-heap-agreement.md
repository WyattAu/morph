# ADR-040: The Borrow–Heap Agreement (D2) — the Projection Bridge, Recorded

## Status

**Accepted** (2026-12-08) — this ADR *records* the decision already
implemented and proved in the tree (`Morph/BorrowHeap.lean` +
`Morph/Proofs/BorrowHeap/Agreement.lean`, S8, 0 sorries). It corrects an
earlier draft of this ADR that proposed a redundant resolution-based
relation without first reading the existing module. The stage-2 item
(NLL kill) is the open question.

## Context

D2 per `docs/STAGED-SCOPE.md`: `WFBorrow` implies `HeapSafe` (or an
explicit `RelBorrowHeap` relation) — "two independently sensible
models, one agreement lemma", unblocking D5.

The two models: `Provenances` = `List Loan` over MIR places, and
`Memory` with `HeapSafe`. The tree already contains the bridge:

* `heapFragment` / `basePlaces` / `canonicalHeap` / `heapOf` in
  `Morph/BorrowHeap.lean`: the projection of a loan set to a memory
  (each base place becomes a one-byte block; a deref anywhere makes the
  projection refuse).
* `wfBorrow_heapSafe_of_projection` in `Morph/Proofs/BorrowHeap/Agreement.lean`:
  a projected heap is `HeapSafe` (backed, scrubbed, fresh) by the
  canonical heap's construction.
* `wfBorrow_heapSafe`: the §4 sketch shape, with the premise.

## Decision (recorded)

**The bridge is the projection `heapOf : Provenances → Option Memory`,
and the agreement is premise-free in its core:**
`heapOf π = some h → HeapSafe h`.

**The stage-1 finding is part of the record**: `WFBorrow` holds of
*every* loan list (`WFBorrow_of_any`) — field-equal loans are equal by
structure eta, so the distinctness premise is never contradictory at
stage 1. The `WFBorrow` premise is kept in the sketch-shaped theorem
because `STAGED-SCOPE.md` §4 demands the shape; the proof's work is the
projection, not the premise.

## What is open (stage 2)

* The NLL kill (`killLoans`, already in the tree) is what makes borrow
  well-formedness real; the stage-2 `WFBorrow` (with lifetimes) is
  where the premise gains content. Named future work, not a silent gap
  (the Agreement.lean header says exactly this).
* The store-typed extension: with ADR-037/039's store, a loan's place
  resolves to a `Memory` cell (`Cell = BlockId × Nat`), and the
  resolution-based relation (the earlier draft's `RelBorrowHeap`:
  resolved, allocated, in-bounds, no iso-conflict) becomes a second,
  richer bridge once ref values are real. It is deliberately NOT added
  now: the projection bridge already covers the current model, and a
  second relation without a consumer would be unproved scaffolding.

## Consequences

* D5's OCap side consumes `wfBorrow_heapSafe`'s projection: the
  capability story is the per-block access right over `heapOf`'s
  canonical heap.
* The next D2 slice is stage-2: the NLL kill's effect on `WFBorrow`.
