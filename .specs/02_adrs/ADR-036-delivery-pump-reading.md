# ADR-036: The Delivery-Pump Reading of `stepActor` (amends ADR-033's Reading A)

## Status

**LANDED** (2026-12-07, commit `cc76c5e`). Accepted provisionally under
the rule-2 dated call (deadline 2026-12-20; on silence the recommended
default proceeds as the working reading — the D-8/D-9 precedent).
Revisable by a later maintainer call; a switch back to Reading A costs
the delivery-phase slices, not the D3 invariant proofs (the containment
and the boundedness preservations restated, not re-founded).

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

## The landing attempt (2026-12-06) and the landing (2026-12-07, `cc76c5e`)

The first landing attempt hit tactic-level mysteries and was reverted
to Reading A (green) to await a fresh focused session. The landing
session resolved every mystery with concrete mechanics:

1. **`split` fires on the OUTERMOST match in the goal** — after the
   pool split, a `cases hmb` on the mailbox leaves the (scrutinee-
   substituted) mailbox match outermost, so the next `split` fires on
   IT (introducing degenerate equations like `[] = []` and binding the
   cons pattern's `List Expr` tail as the "value"). The fix: give every
   layer its own `split` (pool → mailbox → eval); each arm's goal then
   presents the next match outermost. `cases h : e with` works fine for
   equation-level reasoning (it DOES substitute the goal's scrutinee);
   `split` is for branch-structure.
2. **Projections on explicit tuples do not reduce syntactically** —
   after a split, hypotheses/goals still display
   `(ctor, ...).2.1.actors`; any tactic that whnfs (`exact`, `rw`'s
   elaboration) gets through, but patterns in `rcases` may not. Where
   needed, a `have hproj : ... := rfl` transport or a `show` with the
   reduced form discharges it.
3. **`rw` does not close non-Eq goals** — after
   `rw [ids_map_set_eq ...]` the goal is the reduced `Nodup` form; the
   trailing `exact h` (the green proof's second line) is load-bearing.
4. **The scoping design that made the fragment growth land**: the
   blockV branch's IH takes each member's OWN scoping, so a
   per-expression hypothesis (`e = .fvar "msg" → DeliveredCtx ctx`)
   cannot transfer into blocks. The landed design is the inductive
   `FragmentIn` (delivered-backing constructor `FragmentIn.delivered`,
   member-wise `litV/lamV/noneV/blockV`) — the blockV IH applies the
   block's member-wise evidence verbatim, and `FragmentIn.delivered`
   backs any expression in a delivered context (the pump's contract)
   without recursing over `Expr`.

The landed state: `stepActor` delivers (the head bound as `"msg"`,
consumed on success, re-pended on failure), `DeadlockWitness` carries
`ctx`, every D3 theorem has the mailbox-case layer, mailbox
preservation is in tail form, the lookup strong form and its
`find?_set_mailbox` helper are retired (the tail-form disjunction plus
`WFActors` is the per-id scoping), `ActorStmts` grows `fvarMsg`,
`actorStmts_eval_some` scopes via `FragmentIn`,
`stepActor_stepped_of_fragment` states the nil-side scoping
(`FragmentIn Context.empty a.state`), and the delivery-pump executable
pins (delivered-and-consumed, delivered-binding visible, re-pend
verbatim, witnessed re-pend) join the suite. All gates green at
`cc76c5e` (full Lean suite exit 0, 0 sorries, 22/22 native, 30/30
corpus).

## The send-form slice + the D4 bridge (2026-12-07, later commits)

The send-form landed on top of the pump: `stepActor` dispatches
`sendOperands?` (the `.app (.fvar "send") [targetE, msgE]`
head-pattern) before plain evaluation; the dispatch consumes the
delivery first (the re-pend discipline preserved wholesale; a
self-send appends to the consumed mailbox), then `trySend` performs
the gated append; a refusal — the operands failing to evaluate or
type (a negative target refuses, matching no id), or the target
missing or at capacity — is the stuck outcome, the system verbatim.
`DeadlockWitness` grew the `refusedSend` constructor (carrying
`SendRefusal`); every D3 theorem gained the send-case layer; mailbox
preservation is the 4-way form (verbatim / tail / append /
tail-append — the self-send corner); the boundedness gate's discharge
rides on id-uniqueness (`eq_of_mem_of_id_eq` — the gate checks the
FIRST id-match, so duplicate ids would break boundedness: `WFActors`
is a load-bearing premise of `stepActor_preserves_bounded`). Fragment
members never dispatch (`actorStmts_sendOperands?_none`), so the
strengthened progress theorem is send-free-scoped.

The D4 bridge landed beside it: `trySend_none_iff` (the gate as the
runtime's channel-refusal characterization), `SystemDeadlocked` (every
position's step is stuck), `systemDeadlocked_witnessed` (the D3/D4
composition via the full-tuple stuck shape `stepActor_stuck_eq`: a
deadlocked system is witnessed at every position — the runtime never
gets stuck without a witness), and the mutual-capacity deadlock
executable counterexample (two senders at each other's capacity:
`SystemDeadlocked` holds, both refusals witnessed). All gates green
(full Lean suite exit 0, 0 sorries, 22/22 native, 30/30 corpus).
