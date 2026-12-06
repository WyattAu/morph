# ADR-035: Mailbox Boundedness — the Capacity Gate and the Refusal-as-Stuck Discipline

## Status

**Accepted** (2026-12-06, the D4-adjacent design; extends ADR-034's
disposition of the mailbox-boundedness option B).

## Context

The actor model (`Morph.Runtime`) has `spawn`/`send`/`recv`/`stepActor`.
Mailbox growth happens at exactly one point: `send`. The scheduler step
(`stepActor`, Reading A per ADR-033) evaluates state expressions purely —
it never touches mailboxes. The `ActorStmts` fragment (55e7d63) names the
actor-state expressions the never-stuck guarantee covers; v1 admits no
send/recv constructors.

The D4-adjacent mailbox-boundedness theorem needs a discipline that says
what keeps mailboxes finite once send/recv join the fragment.

## Decision

**The capacity gate with the refusal-as-stuck discipline.**

1. **`Actor` gains `cap : Nat`** — the declared mailbox capacity, per
   actor, declared at spawn (`spawn system initial cap`).
2. **`trySend` is the ONLY mailbox growth-point** — the capacity-gated
   send: the target missing or at capacity → the result `none`, the
   system unchanged. A refused send loses the message: the model's
   contract, documented (the alternative — unbounded mailboxes — is
   what the capacity gate exists to prevent).
3. **`MailboxBounded`** — the invariant: every actor's mailbox at most
   its declared capacity. Preserved by every operation:
   - `trySend` (the gate itself — refuses past the capacity),
   - `recv` (shrinks),
   - `spawn` (starts empty),
   - `stepActor` (`stepActor_preserves_bounded`, proved — the twin of
     `WFActors` preservation).
4. **The refusal composes with D3 verbatim**: a capacity-blocked send
   becomes a stuck step — contained (`stepActor_stuck_system_unchanged`),
   witnessed (`actors_progress`), progress-accounted. ZERO new proof
   obligations for the refusal behavior.

## Dispositions

- **B (recv-send pairing / session discipline):** rejected — requires
  protocol tracking across actors (session-types-adjacent); the
  strongest but the most fragile, likely never appropriate for Morph.
- **C (per-step budget counting):** fallback only — a growth-rate bound
  (each round-robin pass adds ≤ k messages), not a static bound.
- **Linear usage types (Gay–Vasconcelos-style static bounds):** the
  1.x+ frontier — statically computed per-channel bounds WITHOUT
  refusal (no message loss). Requires a usage-type system over the
  fragment; not the right cost/benefit for an untyped pipeline today.

## Landed

- Layer 0: `stepActor_preserves_mailboxes` (6aa6b31) — over the current
  model, steps never grow/shrink/reorder any mailbox; every actor in a
  stepped system carries the id and the mailbox of some actor in the
  input.
- Slice 2: the capacity model — `Actor.cap`, `spawn`'s capacity
  parameter, `trySend`, `MailboxBounded`,
  `stepActor_preserves_bounded` (7ba2fb8).

## Remainder (the 1.x slices)

- `ActorStmts.send`/`ActorStmts.recv` constructors (grow-by-constructors
  beside the v1 ones) and the step-level integration: the state
  expression's send-form performs `trySend`; a refused send = the stuck
  outcome (witnessed, contained — D3 covers it verbatim).
- The `MailboxBounded`-preservation restatement over the extended
  fragment (the send-form's capacity gate exercised).
- The `ActorDeadlock` relation bridge stays in D4 proper.
