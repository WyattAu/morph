# ADR-042: The Typed Store Cell and the Per-Block Capability Record

## Status

**Accepted provisionally** (2026-12-09, rule-2 dated call: the
maintainer deadline 2026-12-20; on silence the recommended default
proceeds). Builds on ADR-037 (the store authority), ADR-039 (the store
evaluator), and ADR-041 (the OCap bridge's step 2).

## Context

ADR-041 step 2 is the OCap bridge's semantic content: capabilities must
be *checked* somewhere. The store is the only place with authority, and
`Memory.Block` has no rights record. The same gap blocks the typed ABI
(the one-byte cell of `StoreEval` is a placeholder: no sizes from types,
no layouts).

## Decision

**The block carries its access rights, and the store's accessors check
them.**

1. `Block` gains `rights : List Capability` (`iso` = exclusive,
   `val` = shared read, `ref` = the reference). `Block.make` mints full
   rights (`[.iso, .val, .ref]`) \u2014 the allocating actor owns the block.
2. **The access rule**: `canRead b` = `val` or `iso` held; `canWrite b`
   = `iso` held. `Memory.readByte` requires `canRead`, `writeByte`
   requires `canWrite` (and allocation, as landed).
3. **The cast narrows, never escalates**: `refCast a cap` succeeds only
   if the block holds `cap`, and replaces the held rights with `[cap]`.
   A cast to an unheld capability refuses (the store outcome `none`).
4. **The OCap theorems** (the surviving invariants):
   - *no escalation*: every block's rights after any evaluation are a
     sublist of its rights before \u2014 rights only shrink;
   - *write authorization*: a block whose bytes a store arm modifies
     holds `iso` at the moment of the write.
5. **The typed ABI layout stays open**: this ADR fixes the *rights*
   record, not the byte layout. The layout decision (sizes from `Typ`,
   alignment, the value encoding) is deferred to the slice that
   replaces the one-byte cell \u2014 it needs the compiler's ABI story
   (the runtime's actual word layout), not another model sketch.

## Why this shape

1. **The rights on the block, not the value, is what the AccessGraph
   speaks about**: ADR-041's instantiation has nodes = blocks and
   `Allowed` = a per-block predicate. A value-carried tag cannot say
   "who else holds a right to this block".
2. **Narrowing-only is the OCap essence**: authority is transferred by
   attenuation (`refCast` gives up rights). An operation that widens
   would make the noninterference statement false, not just unproved.
3. **The layout is a compiler fact, not a model choice**: fixing it in
   this ADR would freeze a guess. The rights record is a semantics
   decision; the layout is an ABI reading.

## Consequences

- `Memory.Block`'s literal constructions: only `Block.make` (updated);
  the record updates (`write`, `freeBlock`) tolerate the field.
- `HeapSafe` is unchanged (backing, scrub, freshness) \u2014 the rights
  record is orthogonal; its preservation rides on the same update
  lemmas.
- The AccessGraph instantiation consumes (1) and (2): `Allowed g s o` =
  the block holds the right the operation needs.
- The OCap noninterference statement is the next slice after the
  implementation: two runs agreeing on the attacker-visible blocks'
  rights agree on the observable result.

## Landing record (2026-12-09, second slice)

The rights record and the access gates landed first (`Block.rights`,
`canRead`/`canWrite`, the gated accessors, `writeByte_changed_authorized`);
this slice lands the attenuation and its invariant:

- `castAt`: the cast narrows to exactly `[cap]` when held, refuses
  otherwise; `castAt_spec`/`castAt_getBlock?` pin its behavior.
- `RightsMono` + `evalStore_rights_mono`: no escalation through any
  `RefStmts` evaluation (fuel induction over the fragment).
- Still open per this ADR: the typed ABI layout (deferred explicitly) and
  the OCap noninterference (ADR-041 step 3).

## ABI evidence (2026-12-09)

The layout decision stays open for a concrete reason now recorded: the
compiler's codegen (`codegen/src/main.rs`) lowers only the i64/i8 I/O
subset (print/read/string builtins) — no reference operation is
lowered — and the runtime carries no reference representation either.
The one-byte store cell has no compiler ABI to be replaced by until
references are lowered; the model stays authoritative (ADR-037) and the
layout lands with that compiler slice.
