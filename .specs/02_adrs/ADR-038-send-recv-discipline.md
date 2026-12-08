# ADR-038: The Send/Recv Discipline — Refusal Accounting Now, Linear Usage Types for 1.x

## Status

**Accepted provisionally** (2026-12-08, rule-2 dated call: the
maintainer deadline 2026-12-20; on silence the recommended default
proceeds). Extends ADR-035 (the capacity gate) and ADR-036 (the delivery
pump). Revisable by a later maintainer call.

## Context

The actor fragment now has both halves of the mailbox machinery proved:

- **ADR-035**: mailbox boundedness over the capacity gate
  (`MailboxBounded`), with the gate as the only growth point; a refused
  `trySend` drops the message (the documented contract).
- **ADR-036**: the delivery pump (`stepActor` delivers the head as
  `"msg"`, consumes on success, re-pends on failure) and the send-form
  dispatch (`stepActor` performs `trySend` for send-request states; a
  refusal is the stuck outcome, the system verbatim).
- **D4 bridge**: `SystemDeadlocked` + `systemDeadlocked_witnessed`; the
  mutual-capacity deadlock is an executable counterexample.

What the step-level semantics actually does on refusal is **re-pend,
not lose**: the stuck outcome returns the actor's state unchanged, so
the send expression re-executes on the actor's next turn. The message
is not lost at the step level; the sender makes no progress until the
receiver drains. That is livelock-shaped, and the mutual-capacity
example is its witness.

The open design question (ADR-035's B-queue): what discipline rules
the contention deadlock out? ADR-035 rejected recv-send pairing (B),
kept growth-rate counting (C) as a fallback, and named linear usage
types as the 1.x frontier.

## Decision

**Two layers, two answers.**

**Now (1.0 surface): refusal accounting + detection.**

- Refusal remains the stuck outcome (contained, witnessed, boundedness-
  preserving — all proved). The contract is amended to the precise
  fact: *a refused send re-pends in the sender's state; it never lands,
  and the sender makes no progress until the target drains.*
- The **detection** side is the deliverable: `SystemDeadlocked`
  (every position stuck) with `systemDeadlocked_witnessed` gives the
  runtime a decidable diagnostic (each witness carries the actor, the
  context, and the refusal). Liveness under contention is a
  scheduler-level property, not a per-step one, and this ADR does not
  claim it.
- **recv stays at the step level**: the delivery pump IS recv (one
  message per scheduled step, head, in order). No recv constructor joins
  the `ActorStmts` fragment in 1.x's near term; the fragment stays
  send-free (`actorStmts_sendOperands?_none`) so the strengthened
  progress theorem keeps its scope.

**1.x frontier: linear usage types.**

- Each actor's capacity is a linear resource: `cap` credits are minted
  at spawn, one is consumed per successful send, and a send expression
  requires a credit for its target at type-checking time.
- The soundness statement: a well-typed program never reaches a
  send-refusal (the gate is never hit), so the contention deadlock is
  unrepresentable, not merely detectable. The mutual-capacity example
  would be a type error (each sender's target mailbox has no free
  credit).
- Why not now: the usage discipline needs a type system with linear
  contexts over the actor state expressions, which is a larger design
  than the current untyped evaluator; the fragment-predicate discipline
  (Stage C's lesson) says the gate is the predicate, not the function.

## Why this split

1. **The 1.0 claims stay proved.** Refusal-as-stuck is fully verified
   today; a liveness claim would need a scheduler fairness model that
   does not exist in the tree. Detection is the honest middle.
2. **Linear types are the only option that eliminates the deadlock
   statically.** Recv-send pairing (rejected in ADR-035) deadlocks on
   mutual waits; growth-rate counting only bounds the mailbox, not the
   wait graph. Credits are exactly the wait-for graph's acyclicity,
   checked at the type level.
3. **The step-level re-pend fact changes the contract's wording, not
   its proof.** The containment and witness theorems already say the
   system is verbatim; the ADR only states what that means for the
   message.

## Consequences

- ADR-035's "a refused send loses the message" is amended (re-pend at
  the step level; loss only in the bare `trySend`).
- The 1.x design item: the linear-context type system over actor
  states, the credit minting/consumption rules, and the soundness
  statement (`well-typed ⇒ no refusal`). Recorded in the ledger's 1.x
  section with FREEZE-1.0's out-of-1.0 list.
- The recv constructor's fragment membership is revisited only with the
  type system (its totality needs the mailbox-availability side
  condition, which the credits would provide).
