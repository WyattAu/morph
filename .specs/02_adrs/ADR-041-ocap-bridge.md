# ADR-041: The OCap Bridge (D5's Capability Side)

## Status

**Accepted provisionally** (2026-12-08, rule-2 dated call: the
maintainer deadline 2026-12-20; on silence the recommended default
proceeds). Builds on ADR-037 (the store authority), ADR-039 (the store
evaluator), and ADR-040 (the borrow-heap projection).

## Context

D5's second half per `docs/STAGED-SCOPE.md`: `SecurityFlow`/
`SecurityOCap` bridged to the evaluator with explicit
attacker-observable equivalence.

The pieces:

* **`SecurityOCap`** (the spec): an `AccessGraph` \u2014 nodes, edges,
  `Path`/`Reaches`, `Allowed`, `Authority`, capability roots \u2014 with its
  own proved lemmas (`connectivity_refl`, `reaches_trans`,
  `authority_inheritance_holds`, ...).
* **The runtime**: `Morph.Core.Capability` = `iso | val | ref`, carried
  on `refCreate`/`refCast` values. The store evaluator (`StoreEval`)
  currently ignores the tag (`_cap`): the access checks are not
  enforced anywhere.
* **`Memory`**: blocks carry no capability record \u2014 the authority has
  no place to check a right against.

## Decision

**The OCap bridge proceeds in three steps, and only the first is
landed now; the second is a store-authority extension to be decided
with the typed ABI; the third is the last Stage-D item.**

**Step 1 (landed): the no-ambient-authority facts.**
- `refCreate_loc_live`: any location a creation returns names a live
  block of the resulting store \u2014 authority is only ever minted, never
  fabricated.
- `refCast_eq`: casting returns the operand's value and store verbatim
  \u2014 it re-tags, it never moves.

**Step 2 (open, a decision): the per-block capability record.** The
enforcement point for `iso`/`val`/`ref` is the store access
(load/store/free require the pointer's tag to be compatible with the
block's recorded right). `Memory.Block` has no such record; adding one
is an authority extension on the scale of ADR-037's \u2014 it lands with
the typed ABI (sizes, alignments, layouts), not before. The `AccessGraph`
bridges to the store as: nodes = blocks + the root, edges = the
reachability through stored locations, `Allowed` = the per-block
capability predicate. The spec's proved lemmas then transfer as graph
facts over that instantiation.

**Step 3 (open, the last item): the OCap noninterference.** Stated over
`evalStore`: two runs agreeing on the attacker's accessible blocks agree
on the observable result. It consumes step 2's checks and D5's taint
engine (`eval_agree`/`eval_low_agree`).

## Why this order

1. **The spec bridge without a check is vacuous.** The AccessGraph facts
   are graph theory until the store has rights to talk about \u2014 step 2
   is the semantic content, and it is an authority decision, not a proof.
2. **No-ambient-authority is the one OCap property that holds today**
   (locations are minted only by allocation) and it does not depend on
   the capability record \u2014 so it lands now, with proofs, as the
   fragment's foundation.
3. **The noninterference statement must quantify over the enforced
   semantics**, or it proves nothing about authority \u2014 hence last.

## Consequences

- The next provable slice: the fragment-wide invariant "every location a
  `RefStmts` evaluation returns is live in the resulting store", by
  induction over the fragment (step 1's facts composed through the
  nested ref forms).
- The step-2 decision joins the typed-ABI design (the store's per-block
  rights; the `AccessGraph` instantiation).
- The 1.0 freeze is unaffected: the OCap work is outside the frozen
  surface (FREEZE-1.0's out-of-1.0 list).

## Landing record (2026-12-09)

Step 2 landed as ADR-042 (the per-block rights record, the gated
accessors, the cast attenuation, `evalStore_rights_mono`). Step 3 landed
as `evalStore_ocap_ni`: a program has no ambient authority — it names
only blocks it mints itself (at ids from the initial cursor upward) or
blocks the context hands it — so two stores agreeing on the attacker's
blocks `S` and starting at the same cursor return the same value with `S`
untouched, by the two-run bisimulation `evalStore_ocap_ni_aux` over
`RefStmtsNI` (context reads allowed, location literals not). The context
axis is covered by the hypotheses that every location a context value can
be is an attacker block; the typed ABI remains with ADR-042.
