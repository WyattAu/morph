# ADR-036: The Delivery-Pump Reading of `stepActor` (amends ADR-033's Reading A)

## Status

**Accepted provisionally — LANDING DEFERRED** (2026-12-06, rule-2 dated
call: the maintainer deadline 2026-12-20; on silence the recommended
default proceeds as the working reading — the D-8/D-9 precedent).
Revisable by a later maintainer call; a switch back to Reading A costs
the delivery-phase slices, not the D3 invariant proofs (the containment
and the boundedness preservations restated, not re-founded).

**Landing deferred**: the delivery-pump's implementation restructures
`DeadlockWitness` (the ctx field) and adds a mailbox-case layer to every
D3 theorem — the restructure is the next focused session's slice; the
tree remains on Reading A (green, 0 sorries) until then. The
`stepActor_preserves_mailbox_lookup` theorem (5e36e92) is retired when
this reading lands (see the Consequences).

## Context

ADR-033's Reading A: `stepActor` evaluates the scheduled actor's state
expression with fuel in the EMPTY context — the actor model's messages
(`send`/`recv`, the Runtime functions) are unreachable from the step:
the mailboxes are inert, the actors cannot receive. The ActorStmts
fragment (55e7d63) and the preservation pins (7b6a03f, 6aa6b31, 5e36e92)
are proved against Reading A.

The mailbox-boundedness program (ADR-035) needs the actors to RECEIVE:
the fragment's send/recv constructors and the step-level integration
are the D4 groundwork.

## Decision

**Reading B — the delivery pump.** `stepActor` gains the delivery phase:

1. **Nonempty mailbox**: the head is bound as the `"msg"` free variable
   in the evaluation context (`Context.empty` extended with
   `fvs := [("msg", msg)]`), the state expression evaluates in the
   delivered context; **on success** the head is consumed (the mailbox
   becomes the tail — the message processed), **on failure** the system
   is verbatim (the message re-pends — the robust retry semantics).
2. **Empty mailbox**: the state expression evaluates in the empty
   context (the actor's autonomous behavior — unchanged from Reading A).

**The send-form** (the fragment's growth, the next slice): the state
expression's send-request form (`.app (.fvar "send") [targetE, msgE]`,
the print/read head-pattern) is handled at the step level before the
plain evaluation: `targetE`/`msgE` evaluate (fragment members), then
`trySend` performs the gated append; **a refused send (the target at
capacity) = the stuck outcome** — contained, witnessed, and
boundedness-preserving per ADR-035/D3 verbatim.

## Why this reading (the rigor and the robustness argument)

1. **The D3 invariant proofs survive unchanged where it matters**: the
   stuck step returns the input system VERBATIM (the delivery is
   withdrawn on failure — the message re-pends, the robust retry) —
   `stepActor_stuck_system_unchanged` holds with only mechanical
   mailbox-case additions; containment, witnessed progress, and the
   boundedness preservations restate mechanically.
2. **The single-message pump is the classic actor semantics**: one
   message processed per scheduled step, delivered in order,
   re-pending on failure — the discipline real actor runtimes
   implement (Erlang's selective receive per reduction).
3. **The evaluator stays pure**: the delivery binds in the CONTEXT;
   `evalWithFuel` is untouched — the shared evaluator's purity (the
   D-4 test-oracle contract) is preserved.
4. **The fragment grows by constructors**: `ActorStmts.fvarMsg` (the
   delivered-binding reference — totality-preserving under the
   delivered context) and the send-form join beside the v1 ones.

## Consequences

- The mailbox-lookup preservation (`stepActor_preserves_mailbox_lookup`,
  5e36e92) is RETIRED under Reading B: the delivery changes the
  scheduled actor's mailbox — the per-id lookups are not identical.
  The scoped restatement (the non-scheduled ids unchanged) replaces it.
- The mailbox preservation weakens: the delivered actor's mailbox is
  the input's tail (the message consumed), the others verbatim.
- `actorStmts_eval_some`'s totality: the fragment's `fvarMsg`
  constructor's totality is conditional on the delivered context
  containing `"msg"` — the restatement scopes it.
- The pins: the delivery-pump's executable examples (the nonempty
  mailbox: the head delivered and consumed on success, re-pended on
  failure) join the suite.

## The landing attempt (2026-12-06) and the deferral

The landing attempt restructured the theorems but hit tactic-level
mysteries (the `cases h : e with` equation-generalization did not
substitute the goal's match-scrutinee; the rcases' implicit
unification failed on the projection-chained scrutinee terms) — the
tree was reverted to Reading A (green, 0 sorries) and the landing
deferred to a fresh focused session. The restructure's scope (the
DeadlockWitness's ctx field, the mailbox-case layer in every D3
theorem, the fvarMsg fragment growth, the mailbox preservation's
tail-form weakening, the lookup theorem's retirement) is fully
scoped; the landing's tactic-lessons: prefer `split` (in-place match
destruction) over `cases h : e with` (the equation-generalization);
mirror the GREEN mailbox-preservation's proof-skeleton exactly and
swap the per-arm propositions; expect the projection-chained
scrutinee terms in rcases' unification to need the explicit-implicit
annotations or the rfl-lemma transport first.
