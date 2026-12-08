# ADR-039: Threading the Store Through the Evaluator

## Status

**Accepted provisionally** (2026-12-08, rule-2 dated call: the
maintainer deadline 2026-12-20; on silence the recommended default
proceeds). Extends ADR-037 (the store authority). Revisable by a later
maintainer call.

## Context

ADR-037 decided `Memory.lean` is the authoritative store. The
evaluator's `ref*` arms are still placeholders (`some (.lit (.loc 0))`,
unit) because `evalWithFuel` has no store in scope:

```lean
def evalWithFuel : Nat \u2192 Context \u2192 Expr \u2192 Option Expr
```

The purity of that signature is load-bearing for every landed theorem:
`eval_agree`, `eval_low_agree`, `actorStmts_eval_some`, the actor
progress/containment/preservation theorems, and the differential oracle
(`morph run` must match the cranelift artifact through the same
evaluator). Any store-threading design must keep those scopes intact.

## Decision

**Split the evaluator by the store fragment: keep `evalWithFuel` pure,
add the store-aware evaluator beside it.**

- `RefStmts : Expr \u2192 Prop` \u2014 the fragment naming exactly the
  expressions whose evaluation may touch the store (the ref constructors
  and their closures). The fragment grows by constructors (the D-4
  contract).
- `evalStore : Nat \u2192 Memory \u2192 Context \u2192 Expr \u2192
  Option (Expr \u00d7 Memory)` \u2014 the store-aware evaluator, defined over
  `RefStmts`. Its ref arms consume the authority's accessors
  (`Memory.allocate`, `Memory.readByte`, `Memory.writeByte`,
  `Memory.free` \u2014 the last landed with its `HeapSafe` preservation).
- **The frame lemma** (the bridge): for expressions outside the store
  fragment, the store-aware evaluator is the pure evaluator with the
  store threaded unchanged:
  `evalStore fuel m ctx e = (evalWithFuel fuel ctx e).map (\u00b7, m)`.
  Every existing theorem keeps its scope by this lemma \u2014 nothing is
  restated.
- The actor step integrates by the same split: the scheduled actor's
  state is evaluated with `evalStore` and the `Memory` threaded where
  the `Heap` is threaded today (`HeapView` carries the agreement).

## The alternatives, and why not

1. **A store parameter on `evalWithFuel` itself** (every caller returns
   a pair): restates all of the listed theorems over the pair type for a
   capability only the ref fragment uses. The fragment discipline (Stage
   C's lesson) says the predicate is the gate \u2014 this widens the
   function instead.
2. **A state monad** (`StateM Memory`): the do-notation arms stay
   readable but every proof about the evaluator becomes monadic \u2014 the
   `bind_congr`-style reasoning generalizes, but the existing proofs are
   all written against `Option`'s bind.
3. **The store inside `Context`**: unsound \u2014 mutations could not be
   observed in the result (`Option Expr` carries no store back).
4. **A global mutable store**: not a model; no purity, no proofs.

## Consequences

- The next slice: `RefStmts`, `evalStore`'s ref arms with their
  differential pins, and the frame lemma.
- D1's memory-level core is complete independently (HeapSafe preserved by
  allocate/free/write) \u2014 the store fragment consumes it, it does not
  re-found it.
- D2 (`WFBorrow \u21d2 HeapSafe`) is stated over the authority; the
  borrow-pointer agreement is the fingerprint (the pointer's block
  reference is a `Memory` id).
- D5's OCap side consumes the store fragment: a capability is a block's
  access right, and the noninterference statement quantifies over
  `evalStore`.
