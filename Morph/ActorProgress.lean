/- Copyright 2024-2025 The Morph Project Authors
SPDX-License-Identifier: Apache-2.0
-/

import Morph.Runtime

/-!
# Actor progress: the D3 statement, made real (S16 pulled forward)

`docs/STAGED-SCOPE.md` §4 sketches `actors_progress` — a well-formed actor
system never gets stuck without a witness. The sketch's names were
placeholders; this module makes them real against the `stepActor`
delivery-pump reading (Reading B, **ADR-036 — landed**): a nonempty
mailbox's head is bound as `"msg"` and the state evaluates in the
delivered context (success consumes the head; failure re-pends it and
the system returns verbatim); an empty mailbox evaluates in the empty
context exactly as Reading A did.

What is here:

* `WFActors` — distinct actor ids (routing and the round-robin index name
  actors by id, so duplicates would make `send`/`recv` ambiguous).
* `DeadlockWitness` — the stuck step's witness: the scheduled actor, its
  pool position, the scheduling equation, the step's evaluation context
  (the delivered message bound as `"msg"` when the mailbox is nonempty,
  empty otherwise), and the failing evaluation.
* `actors_progress` — **proved**: a stuck step always carries such a
  witness. Note the statement is stronger than the sketch: no `WFActors`
  hypothesis is needed — a stuck step is witnessed whether or not the
  system is well-formed.

The §7 call landed as **ADR-034** (2026-11-27): D3's invariant is crash
containment + witnessed progress — both proved below, no further decision
needed. What this module now adds is the **S16 remainder**: the
`ActorStmts` fragment predicate naming exactly which actor states the
never-stuck guarantee covers, its totality theorem, and the system-level
corollary (fragment systems never step to `.stuck` — the strengthened
restatement of `actors_progress` over the fragment). The predicate grows
by new constructors beside the old ones (the D-4 contract,
`BranchStmts` precedent); operator trees join when the fragment grows
value-typed constructors.
-/

namespace Morph.ActorProgress

open Morph.Runtime Morph.Executable Morph.Syntax Morph.Core

/-! ## Well-formedness -/

/-- Distinct actor ids: routing (`send`/`recv` match on `Actor.id`) and the
round-robin index both name actors by id, so duplicates would make the
scheduler and the mailbox ambiguous. -/
def WFActors (system : ActorSystem) : Prop :=
  (system.actors.map Actor.id).Nodup

/-! ## The witness -/

/-- A stuck step is witnessed by the scheduled actor: it exists in the pool
at the round-robin position, and its state expression failed to evaluate
within the fuel budget in the step's evaluation context — the delivered
message bound as `"msg"` when the mailbox is nonempty, the empty context
otherwise (ADR-036's delivery pump). -/
structure DeadlockWitness (system : ActorSystem) (fuel turn : Nat) where
  actor : Actor
  atIdx : Nat
  scheduled : system.actors[atIdx]? = some actor
  scheduledIdx : atIdx = turn % system.actors.length
  ctx : Morph.Executable.Context
  unevaluable : evalWithFuel fuel ctx actor.state = none

/-! ## Progress -/

/-- **A stuck step is witnessed** (D3 statement, S16 exit shape). Stronger
than the §4 sketch: no `WFActors` hypothesis is needed — a stuck step names
the scheduled actor, its evaluation context, and its failing evaluation,
whether or not the system is well-formed. -/
theorem actors_progress (system : ActorSystem) (fuel turn : Nat)
    (heap : Heap) (stack : Stack) :
    stepActor fuel system turn heap stack = (.stuck, system, heap, stack) →
    Nonempty (DeadlockWitness system fuel turn) := by
  unfold stepActor
  cases hidx : system.actors[turn % system.actors.length]? with
  | none => intro heq; simp at heq
  | some actor =>
      cases hmb : actor.mailbox with
      | nil =>
          -- autonomy: the empty context (Reading A's phase, unchanged)
          cases hval : evalWithFuel fuel Context.empty actor.state with
          | none =>
              intro heq
              exact ⟨⟨actor, turn % system.actors.length, hidx, rfl,
                Context.empty, hval⟩⟩
          | some v => intro heq; simp [stepActor, hmb, hval] at heq
      | cons msg tail =>
          -- delivery: the head bound as "msg" (ADR-036)
          cases hval : evalWithFuel fuel
              { Context.empty with fvs := [("msg", msg)] } actor.state with
          | none =>
              intro heq
              exact ⟨⟨actor, turn % system.actors.length, hidx, rfl,
                { Context.empty with fvs := [("msg", msg)] }, hval⟩⟩
          | some v => intro heq; simp [stepActor, hmb, hval] at heq

/-- **Stuck steps contain themselves**: when a step is stuck, the returned
system is the input system — the failed evaluation left every other actor's
state, every mailbox, and `nextId` untouched. This is the D3 containment
fact under the delivery pump (ADR-036): the delivery is withdrawn on
failure — the message re-pends (the robust retry), so the stuck branch
returns the input system verbatim. -/
theorem stepActor_stuck_system_unchanged (system : ActorSystem) (fuel turn : Nat)
    (heap : Heap) (stack : Stack)
    (h : (stepActor fuel system turn heap stack).1 = .stuck) :
    (stepActor fuel system turn heap stack).2.1 = system := by
  unfold stepActor
  cases hidx : system.actors[turn % system.actors.length]? with
  | none => rfl
  | some actor =>
      cases hmb : actor.mailbox with
      | nil =>
          cases hval : evalWithFuel fuel Context.empty actor.state with
          | none => simp [stepActor, hmb, hval] at h ⊢
          | some v => simp [stepActor, hidx, hmb, hval] at h
      | cons msg tail =>
          cases hval : evalWithFuel fuel
              { Context.empty with fvs := [("msg", msg)] } actor.state with
          | none => simp [stepActor, hmb, hval] at h ⊢
          | some v => simp [stepActor, hidx, hmb, hval] at h

/-! ## Preservation -/

/-- The actor-id map is invariant under `List.set` at a position whose
old occupant carries the same id (the step replaces one actor's state
expression; ids never change). -/
theorem ids_map_set_eq (l : List Actor) (a : Actor) (i : Nat)
    (hi : i < l.length) (hid : a.id = (l[i]'hi).id) :
    (l.set i a).map Actor.id = l.map Actor.id := by
  induction l generalizing i a with
  | nil => cases hi
  | cons x xs ih =>
      cases i with
      | zero =>
          rw [List.set_cons_zero, List.map_cons, List.map_cons, hid]
          simp
      | succ n =>
          rw [List.set_cons_succ, List.map_cons, List.map_cons,
            ih a n (Nat.lt_of_succ_lt_succ hi) hid]

/-- **WFActors preservation** — the ADR-034 candidate pin, now landed:
a step (stuck or stepped) leaves the id map unduplicated. The step
replaces one actor's state expression; ids never change, so
`WFActors` carries over the scheduler's round-robin unchanged — the
hypothesis D4's round-robin argument chains on. -/
theorem stepActor_preserves_WFActors (system : ActorSystem) (fuel turn : Nat)
    (heap : Heap) (stack : Stack) (h : WFActors system) :
    WFActors (stepActor fuel system turn heap stack).2.1 := by
  unfold stepActor WFActors
  split
  · exact h
  · rename_i actor heq
    obtain ⟨hi, hget⟩ := List.getElem?_eq_some_iff.mp heq
    split
    · split
      · rename_i v heq2
        rw [ids_map_set_eq system.actors { actor with state := v }
          (turn % system.actors.length) hi (by rw [hget])]
        exact h
      · exact h
    · rename_i msg tail _
      split
      · rename_i v heq2
        rw [ids_map_set_eq system.actors
          { actor with state := v, mailbox := tail }
          (turn % system.actors.length) hi (by rw [hget])]
        exact h
      · exact h

/-! ## Mailbox preservation (the D4-adjacent foundation) -/

/-- Membership in a `set`-updated list: the element is the new occupant
or a survivor of the original list. -/
theorem mem_set_eq_or_mem {a b : Actor} {l : List Actor} {i : Nat}
    (h : a ∈ l.set i b) :
    a = b ∨ a ∈ l := by
  induction l generalizing i with
  | nil => exact absurd h (by simp)
  | cons x xs ih =>
      cases i with
      | zero =>
          simp only [List.set_cons_zero, List.mem_cons] at h
          rcases h with hEq | h'
          · subst hEq
            exact Or.inl rfl
          · exact Or.inr (List.mem_cons_of_mem _ h')
      | succ n =>
          simp only [List.set_cons_succ, List.mem_cons] at h
          rcases h with hEq | h'
          · subst hEq
            exact Or.inr (List.mem_cons.mpr (Or.inl rfl))
          · rcases ih h' with hEq' | hmem'
            · exact Or.inl hEq'
            · exact Or.inr (List.mem_cons.mpr (Or.inr hmem'))

/-- **Mailbox preservation** (the D4-adjacent foundation, ADR-035's
layer 0, restated for the delivery pump): every actor in a stepped
system carries the id of some actor in the input system, and its
mailbox is either that actor's mailbox verbatim or its tail (the head
consumed — the message processed). The second disjunct is the delivery
pump at work: a step never grows, reorders, or resurrects a mailbox.
With `WFActors` (distinct ids) this is the per-id scoping that replaces
the retired lookup strong form (ADR-036): the scheduled id's mailbox is
the tail, every other id's is verbatim. The send/recv discipline
(ADR-035) extends this slice, it does not replace it. -/
theorem stepActor_preserves_mailboxes (system : ActorSystem) (fuel turn : Nat)
    (heap : Heap) (stack : Stack) :
    ∀ a ∈ (stepActor fuel system turn heap stack).2.1.actors,
      ∃ a₀ ∈ system.actors, a.id = a₀.id ∧
        (a.mailbox = a₀.mailbox ∨ a.mailbox = a₀.mailbox.drop 1) := by
  unfold stepActor
  split
  · intro a ha
    exact ⟨a, ha, rfl, Or.inl rfl⟩
  · rename_i actor heq
    obtain ⟨hi, hget⟩ := List.getElem?_eq_some_iff.mp heq
    have hmem : actor ∈ system.actors := by
      obtain ⟨_, hget⟩ := List.getElem?_eq_some_iff.mp heq
      exact hget ▸ List.getElem_mem hi
    split
    · split
      · rename_i v heq2
        intro a ha
        rcases mem_set_eq_or_mem ha with rfl | ha'
        · exact ⟨actor, hmem, rfl, Or.inl rfl⟩
        · exact ⟨a, ha', rfl, Or.inl rfl⟩
      · intro a ha
        exact ⟨a, ha, rfl, Or.inl rfl⟩
    · rename_i msg tail hmb'
      split
      · rename_i v heq2
        intro a ha
        rcases mem_set_eq_or_mem ha with rfl | ha'
        · -- the delivered actor: the mailbox is the input's tail (the
          -- head consumed — the message processed)
          refine ⟨actor, hmem, rfl, Or.inr ?_⟩
          simp [hmb']
        · exact ⟨a, ha', rfl, Or.inl rfl⟩
      · intro a ha
        exact ⟨a, ha, rfl, Or.inl rfl⟩

/-- **`MailboxBounded` preservation** (ADR-035): a step preserves the
mailbox-boundedness invariant. The step replaces one actor's state
expression; that actor's mailbox and capacity move verbatim — or, on a
delivery, the mailbox shrinks to its tail (a shrink of a mailbox that
respected the old capacity) — and every other actor's moves verbatim:
the invariant carries over the round-robin unchanged, the twin of
`WFActors` preservation. -/
theorem stepActor_preserves_bounded (system : ActorSystem) (fuel turn : Nat)
    (heap : Heap) (stack : Stack) (h : MailboxBounded system) :
    MailboxBounded (stepActor fuel system turn heap stack).2.1 := by
  unfold stepActor MailboxBounded
  split
  · intro a ha
    exact h a ha
  · rename_i actor heq
    obtain ⟨hi, hget⟩ := List.getElem?_eq_some_iff.mp heq
    have hmem : actor ∈ system.actors := by
      obtain ⟨_, hget⟩ := List.getElem?_eq_some_iff.mp heq
      exact hget ▸ List.getElem_mem hi
    split
    · split
      · rename_i v heq2
        intro a ha
        rcases mem_set_eq_or_mem ha with rfl | ha'
        · -- the updated actor: mailbox and cap verbatim
          exact h actor hmem
        · exact h a ha'
      · intro a ha
        exact h a ha
    · rename_i msg tail hmb'
      split
      · rename_i v heq2
        intro a ha
        rcases mem_set_eq_or_mem ha with rfl | ha'
        · -- the delivered actor: the mailbox is the tail (the head
          -- consumed); the cap verbatim; the tail is a shrink of the
          -- old mailbox, which respected the old capacity
          have h1 : actor.mailbox.length ≤ actor.cap := h actor hmem
          rw [hmb'] at h1
          simp at h1
          show tail.length ≤ actor.cap
          omega
        · exact h a ha'
      · intro a ha
        exact h a ha

/-! ## The actor-statement fragment (S16 remainder) -/

/-- **`ActorStmts`** — the actor-state fragment: expressions whose
evaluation cannot fail. v1 admits exactly

* literals (`.lit v` — values are total),
* lambdas (`.lam n body` — closures are values),
* the `none` value,
* blocks of fragment members (sequencing totals),
* the delivered-binding reference `.fvar "msg"` (ADR-036: total in the
  delivered context — the lookup yields the bound expression verbatim —
  scoped by `DeliveredCtx` in `actorStmts_eval_some`).

each a constructor whose `evalWithFuel` arm cannot refuse under the
fragment's context discipline. The predicate grows by new constructors
beside the old ones (the D-4 contract); operator trees join when the
fragment grows value-typed constructors. The mailbox send/recv request
forms join at the step level (ADR-036's send-form design). -/
inductive ActorStmts : Expr → Prop where
  | litV (v : Morph.Core.Value) : ActorStmts (.lit v)
  | lamV (n : Nat) (body : Expr) : ActorStmts (.lam n body)
  | noneV : ActorStmts .none_
  | blockV (es : List Expr) (hall : ∀ e ∈ es, ActorStmts e) :
      ActorStmts (.block es)
  | fvarMsg : ActorStmts (.fvar "msg")

/-- The delivered context (ADR-036): the delivery pump has bound the
mailbox head as `"msg"` — the lookup yields the delivered expression.
This is the scoping the `fvarMsg` fragment member's totality consumes:
`.fvar n` evaluates to the bound expression verbatim, so any binding
delivers; the scoping is presence, not shape. -/
def DeliveredCtx (ctx : Morph.Executable.Context) : Prop :=
  ∃ m : Expr, ctx.getFv? "msg" = some m

/-- The delivered-binding scoping (ADR-036): an expression is
fragment-total in `ctx` when it is backed by an actual delivery (the
pump's nonempty-mailbox phase — any expression is total there), or is
itself one of the unconditional members (literal, closure, `none`), or
a block whose members are. This is the shape `actorStmts_eval_some`'s
induction consumes (block members take their own scoping as the IH's
hypothesis, verbatim). -/
inductive FragmentIn (ctx : Morph.Executable.Context) : Expr → Prop where
  | delivered (e : Expr) : DeliveredCtx ctx → FragmentIn ctx e
  | litV (v : Morph.Core.Value) : FragmentIn ctx (.lit v)
  | lamV (n : Nat) (body : Expr) : FragmentIn ctx (.lam n body)
  | noneV : FragmentIn ctx .none_
  | blockV (es : List Expr) (hall : ∀ m ∈ es, FragmentIn ctx m) :
      FragmentIn ctx (.block es)

/-- The fuel a fragment member needs: literals, closures, `none`, and
the delivered-binding reference evaluate in one step; a block costs one
step past its members' costs (the runner computes the bound directly). -/
def ActorStmtsFuel : Expr → Nat
  | .lit _ => 1
  | .lam _ _ => 1
  | .none_ => 1
  | .block es => es.foldr (fun e acc => max (ActorStmtsFuel e + 1) acc) 1
  | _ => 1

/-- A member's cost is bounded by its block's cost. -/
theorem ActorStmtsFuel_le_block {e : Expr} {es : List Expr} (he : e ∈ es) :
    ActorStmtsFuel e + 1 ≤ es.foldr (fun a acc => max (ActorStmtsFuel a + 1) acc) 1 := by
  induction es with
  | nil => exact absurd he (by simp)
  | cons a as ih =>
      simp only [List.mem_cons] at he
      rcases he with rfl | he'
      · exact Nat.le_max_left _ _
      · have := ih he'
        exact Nat.le_trans this (Nat.le_max_right _ _)

/-- The foldr bound is positive (any block costs at least one step). -/
theorem ActorStmtsFuel_block_pos (es : List Expr) :
    1 ≤ es.foldr (fun a acc => max (ActorStmtsFuel a + 1) acc) 1 := by
  induction es with
  | nil => exact Nat.le_refl _
  | cons a as ih => exact Nat.le_trans ih (Nat.le_max_right _ _)

/-- `mapM` over all-some evaluations cannot fail. -/
theorem evalWithFuel_mapM_some {fuel : Nat} {ctx : Context} {es : List Expr}
    (hall : ∀ e ∈ es, ∃ v, evalWithFuel fuel ctx e = some v) :
    ∃ vs : List Expr, es.mapM (evalWithFuel fuel ctx) = some vs := by
  induction es with
  | nil => exact ⟨[], rfl⟩
  | cons e es ih =>
      obtain ⟨v, hv⟩ := hall e (List.mem_cons.mpr (Or.inl rfl))
      obtain ⟨vs, hvs⟩ := ih (fun x hx => hall x (List.mem_cons_of_mem _ hx))
      exact ⟨v :: vs, by simp [hv, hvs]⟩

/-- **Fragment totality** (the S16 exit shape, scoped per ADR-036): a
member evaluates to some value under any fuel at least its computed
cost, in any context that scopes it (`FragmentIn`) — the
delivered-binding reference requires an actual delivery, which is what
the delivery pump guarantees in the step's nonempty-mailbox phase. -/
theorem actorStmts_eval_some (e : Expr) (h : ActorStmts e) (ctx : Context)
    (hmsg : FragmentIn ctx e) :
    ∀ fuel, ActorStmtsFuel e ≤ fuel → ∃ v, evalWithFuel fuel ctx e = some v := by
  induction h with
  | litV v =>
      intro fuel hf
      cases fuel with
      | zero => simp [ActorStmtsFuel] at hf
      | succ fuel' => exact ⟨.lit v, by simp [evalWithFuel]⟩
  | lamV n body =>
      intro fuel hf
      cases fuel with
      | zero => simp [ActorStmtsFuel] at hf
      | succ fuel' => exact ⟨.lam n body, by simp [evalWithFuel]⟩
  | noneV =>
      intro fuel hf
      cases fuel with
      | zero => simp [ActorStmtsFuel] at hf
      | succ fuel' => exact ⟨.lit .none, by simp [evalWithFuel]⟩
  | blockV es hall ih =>
      intro fuel hf
      simp only [ActorStmtsFuel] at hf
      have hpos := ActorStmtsFuel_block_pos es
      -- the block's members' scoping: from the delivered backing or the
      -- block constructor's own member-wise evidence
      have hallEff : ∀ m ∈ es, FragmentIn ctx m := by
        cases hmsg with
        | delivered _ hdel => exact fun m _ => FragmentIn.delivered m hdel
        | blockV _ hall' => exact hall'
      cases fuel with
      | zero => omega
      | succ fuel' =>
          obtain ⟨vs, hmap⟩ := evalWithFuel_mapM_some (fun e he =>
            ih e he (hallEff e he) fuel' (by
              have h1 : ActorStmtsFuel e + 1 ≤
                es.foldr (fun a acc => max (ActorStmtsFuel a + 1) acc) 1 :=
                ActorStmtsFuel_le_block he
              have := hf
              omega))
          cases hvs' : vs with
          | nil => exact ⟨.lit .unit, by simp [evalWithFuel, hmap, hvs']⟩
          | cons v0 rest =>
              exact ⟨vs.getLast!, by simp [evalWithFuel, hmap, hvs']⟩
  | fvarMsg =>
      intro fuel hf
      cases fuel with
      | zero => simp [ActorStmtsFuel] at hf
      | succ fuel' =>
          have hdel : DeliveredCtx ctx := by
            cases hmsg with
            | delivered _ hdel => exact hdel
          obtain ⟨m, hm⟩ := hdel
          exact ⟨m, by simp [evalWithFuel, hm]⟩

/-- **The strengthened `actors_progress`** (ADR-034's restatement over
the fragment, scoped per ADR-036): a system whose every actor's state is
in the fragment — with the scheduler's fuel at least each scheduled
state's cost — never steps to `.stuck`; the progress witness is never
needed. The scoping: an empty-mailbox actor's state may not be the
delivered-binding reference (nothing delivers in the empty context) —
the pump's contract, one clause wide. -/
theorem stepActor_stepped_of_fragment (system : ActorSystem) (fuel turn : Nat)
    (heap : Heap) (stack : Stack)
    (hall : ∀ a ∈ system.actors, ActorStmts a.state)
    (hcost : ∀ a ∈ system.actors, ActorStmtsFuel a.state ≤ fuel)
    (hmsg : ∀ a ∈ system.actors, FragmentIn Context.empty a.state) :
    (stepActor fuel system turn heap stack).1 = .stepped := by
  unfold stepActor
  cases hidx : system.actors[turn % system.actors.length]? with
  | none => rfl
  | some actor =>
      have hmem : actor ∈ system.actors := by
        obtain ⟨hi, hget⟩ := List.getElem?_eq_some_iff.mp hidx
        exact hget ▸ List.getElem_mem hi
      cases hmb : actor.mailbox with
      | nil =>
          -- autonomy: the empty context; the state's scoping is the
          -- hypothesis's (it must not lean on a delivery — none happens)
          obtain ⟨v, hv⟩ := actorStmts_eval_some actor.state (hall actor hmem)
            Context.empty (hmsg actor hmem) fuel (hcost actor hmem)
          simp [hv, hmb]
      | cons msg tail =>
          -- delivery: the pump has bound the head as "msg" — the
          -- delivered context scopes every state verbatim
          have hdel : DeliveredCtx { Context.empty with fvs := [("msg", msg)] } :=
            ⟨msg, by simp [Context.getFv?]⟩
          obtain ⟨v, hv⟩ := actorStmts_eval_some actor.state (hall actor hmem)
            { Context.empty with fvs := [("msg", msg)] }
            (FragmentIn.delivered _ hdel) fuel (hcost actor hmem)
          simp [hv, hmb]

/-! ## Fragment pins -/

/-- A literal is in the fragment and evaluates at its cost. -/
example : ActorStmts (.lit (.int 3)) := .litV _

example : ∃ v, Morph.Executable.evalWithFuel 256 Morph.Executable.Context.empty
    (.lit (.int 3)) = some v :=
  actorStmts_eval_some _ (.litV _) _ (.litV _) 256
    (by simp [ActorStmtsFuel])

/-- A lambda is in the fragment and evaluates (closures are values). -/
example : ActorStmts (.lam 0 (.bvar 0)) := .lamV _ _

/-- The two-literal block's membership discharge (the concrete-list
special case; general fragment lists grow with the constructors). -/
theorem twoLitBlock : ∀ e ∈ ([.lit (.int 1), .lit (.int 2)] : List Expr),
    ActorStmts e := by
  intro e he
  simp only [List.mem_cons] at he
  rcases he with rfl | rfl | h
  · exact .litV _
  · exact .litV _
  · exact absurd h List.not_mem_nil

/-- A block of literals is in the fragment; its cost covers both
members plus the block step. -/
example : ActorStmts (.block [.lit (.int 1), .lit (.int 2)]) :=
  .blockV _ twoLitBlock

example : ActorStmtsFuel (.block [.lit (.int 1), .lit (.int 2)]) = 2 := by
  simp [ActorStmtsFuel]

example : ∃ v, Morph.Executable.evalWithFuel 2 Morph.Executable.Context.empty
    (.block [.lit (.int 1), .lit (.int 2)]) = some v :=
  actorStmts_eval_some _ (.blockV _ twoLitBlock) _
    (FragmentIn.blockV _ (fun m hm => by
      simp only [List.mem_cons] at hm
      rcases hm with rfl | rfl | h
      · exact .litV _
      · exact .litV _
      · exact absurd h List.not_mem_nil)) 2
    (by simp [ActorStmtsFuel])

/-- A free variable is NOT in the fragment — the executable
counterexample: it sticks, with the witness `actors_progress` names.
The one exception is the delivered-binding reference itself, whose
totality is scoped to the delivered context (ADR-036). -/
example (x : String) (hx : x ≠ "msg") : ¬ ActorStmts (.fvar x) := by
  intro h
  cases h with
  | fvarMsg => exact absurd rfl hx

/-- The delivered-binding reference IS in the fragment. -/
example : ActorStmts (.fvar "msg") := .fvarMsg

/-- Its totality under a delivered context: the bound expression comes
back verbatim. -/
example : ∃ v, Morph.Executable.evalWithFuel 1
    { Morph.Executable.Context.empty with fvs := [("msg", .lit (.int 7))] }
    (.fvar "msg") = some v :=
  actorStmts_eval_some _ .fvarMsg _ (FragmentIn.delivered _ ⟨_, rfl⟩) 1
    (by simp [ActorStmtsFuel])

/-! ## Pins -/

/-- The empty pool steps trivially. -/
example : stepActor 256 emptyActorSystem 0 [] [] =
    (.stepped, emptyActorSystem, [], []) := rfl

/-- A literal-state actor steps and keeps its value: completion is
idempotent. -/
private def aLit : Actor := { id := 0, state := .lit (.int 3), mailbox := [], cap := 4 }

private def sysLit : ActorSystem := { actors := [aLit], nextId := 1 }

example : (stepActor 256 sysLit 0 [] []).1 = .stepped := rfl

example : (stepActor 256 sysLit 0 [] []).2.1.actors[0]? =
    some { id := 0, state := .lit (.int 3), mailbox := [], cap := 4 } := rfl

/-- An unbound variable sticks — with a witness naming the actor (the
empty mailbox → the empty context, per the pump's autonomy phase). -/
private def aFvar : Actor := { id := 0, state := .fvar "x", mailbox := [], cap := 4 }

private def sysFvar : ActorSystem := { actors := [aFvar], nextId := 1 }

example : (stepActor 256 sysFvar 0 [] []).1 = .stuck := rfl

example : Nonempty (DeadlockWitness sysFvar 256 0) :=
  ⟨⟨aFvar, 0, rfl, rfl, Context.empty, rfl⟩⟩

/-- Fuel exhaustion is `stuck`, witnessed the same way. -/
example : Nonempty (DeadlockWitness sysFvar 0 0) :=
  ⟨⟨aFvar, 0, rfl, rfl, Context.empty, rfl⟩⟩

/-! ## Delivery-pump pins (ADR-036) -/

/-- The delivery pump: a nonempty mailbox's head is delivered, and a
successful step consumes it (the mailbox becomes the tail — the
message processed). -/
private def aRecv : Actor :=
  { id := 0, state := .lit (.int 0), mailbox := [.lit (.int 7)], cap := 4 }

private def sysRecv : ActorSystem := { actors := [aRecv], nextId := 1 }

example : (stepActor 256 sysRecv 0 [] []).2.1.actors[0]?.map Actor.mailbox =
    some ([] : List Expr) := rfl

/-- The delivered binding is visible to the state expression: an
`.fvar "msg"` state evaluates to the delivered message. -/
private def aMsg : Actor :=
  { id := 0, state := .fvar "msg", mailbox := [.lit (.int 7)], cap := 4 }

private def sysMsg : ActorSystem := { actors := [aMsg], nextId := 1 }

example : (stepActor 256 sysMsg 0 [] []).2.1.actors[0]?.map (·.state) =
    some (.lit (.int 7)) := rfl

/-- The re-pend: a failing delivery (the robust retry) leaves the
system verbatim — stuck, contained, the message pends again. -/
private def aStuckMsg : Actor :=
  { id := 0, state := .fvar "x", mailbox := [.lit (.int 7)], cap := 4 }

private def sysStuckMsg : ActorSystem := { actors := [aStuckMsg], nextId := 1 }

example : stepActor 256 sysStuckMsg 0 [] [] =
    (.stuck, sysStuckMsg, [], []) := rfl

/-- And it is witnessed — the evaluation context is the delivered one. -/
example : Nonempty (DeadlockWitness sysStuckMsg 256 0) :=
  ⟨⟨aStuckMsg, 0, rfl, rfl,
    { Context.empty with fvs := [("msg", .lit (.int 7))] }, rfl⟩⟩

end Morph.ActorProgress
