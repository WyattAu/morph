/- Copyright 2024-2025 The Morph Project Authors
SPDX-License-Identifier: Apache-2.0
-/

import Morph.Runtime

/-!
# Actor progress: the D3 statement, made real (S16 pulled forward)

`docs/STAGED-SCOPE.md` §4 sketches `actors_progress` — a well-formed actor
system never gets stuck without a witness. The sketch's names were
placeholders; this module makes them real against the Reading-A `stepActor`
(ADR-033; the interface decision is recorded, so drafting was unblocked
ahead of the S16 slot by maintainer direction).

What is here:

* `WFActors` — distinct actor ids (routing and the round-robin index name
  actors by id, so duplicates would make `send`/`recv` ambiguous).
* `DeadlockWitness` — the stuck step's witness: the scheduled actor, its
  pool position, the scheduling equation, and its failing evaluation.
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
within the fuel budget. -/
structure DeadlockWitness (system : ActorSystem) (fuel turn : Nat) where
  actor : Actor
  atIdx : Nat
  scheduled : system.actors[atIdx]? = some actor
  scheduledIdx : atIdx = turn % system.actors.length
  unevaluable : evalWithFuel fuel Context.empty actor.state = none

/-! ## Progress -/

/-- **A stuck step is witnessed** (D3 statement, S16 exit shape). Stronger
than the §4 sketch: no `WFActors` hypothesis is needed — a stuck step names
the scheduled actor and its failing evaluation whether or not the system is
well-formed. -/
theorem actors_progress (system : ActorSystem) (fuel turn : Nat)
    (heap : Heap) (stack : Stack) :
    stepActor fuel system turn heap stack = (.stuck, system, heap, stack) →
    Nonempty (DeadlockWitness system fuel turn) := by
  unfold stepActor
  cases hidx : system.actors[turn % system.actors.length]? with
  | none => intro heq; simp at heq
  | some actor =>
      cases hval : evalWithFuel fuel Context.empty actor.state with
      | none =>
          intro heq
          exact ⟨⟨actor, turn % system.actors.length, hidx, rfl, hval⟩⟩
      | some v => intro heq; simp [stepActor, hval] at heq

/-- **Stuck steps contain themselves**: when a step is stuck, the returned
system is the input system — the failed evaluation left every other actor's
state, every mailbox, and `nextId` untouched. This is the D3 containment
fact under Reading A, and it is definitional: the stuck branch returns the
input system verbatim. -/
theorem stepActor_stuck_system_unchanged (system : ActorSystem) (fuel turn : Nat)
    (heap : Heap) (stack : Stack)
    (h : (stepActor fuel system turn heap stack).1 = .stuck) :
    (stepActor fuel system turn heap stack).2.1 = system := by
  unfold stepActor
  cases hidx : system.actors[turn % system.actors.length]? with
  | none => rfl
  | some actor =>
      cases hval : evalWithFuel fuel Context.empty actor.state with
      | none => simp [stepActor, hval] at h ⊢
      | some v => simp [stepActor, hidx, hval] at h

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
    · rename_i v heq
      have hid : ({ actor with state := v } : Actor).id =
          (system.actors[turn % system.actors.length]'hi).id := by
        rw [hget]
      rw [ids_map_set_eq system.actors { actor with state := v }
        (turn % system.actors.length) hi hid]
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
layer 0): every actor in a stepped system carries the id and the
mailbox of some actor in the input system — a step evaluates state
expressions and nothing else; mailboxes move verbatim. Over the
current model this IS mailbox boundedness: steps never grow, shrink,
or reorder any mailbox. The send/recv discipline (ADR-035) extends
this slice, it does not replace it. -/
theorem stepActor_preserves_mailboxes (system : ActorSystem) (fuel turn : Nat)
    (heap : Heap) (stack : Stack) :
    ∀ a ∈ (stepActor fuel system turn heap stack).2.1.actors,
      ∃ a₀ ∈ system.actors, a.id = a₀.id ∧ a.mailbox = a₀.mailbox := by
  unfold stepActor
  split
  · intro a ha
    exact ⟨a, ha, rfl, rfl⟩
  · rename_i actor heq
    obtain ⟨hi, hget⟩ := List.getElem?_eq_some_iff.mp heq
    have hmem : actor ∈ system.actors := by
      obtain ⟨_, hget⟩ := List.getElem?_eq_some_iff.mp heq
      exact hget ▸ List.getElem_mem hi
    split
    · rename_i v heq
      have hid : ({ actor with state := v } : Actor).id =
          (system.actors[turn % system.actors.length]'hi).id := by
        rw [hget]
      intro a ha
      rcases mem_set_eq_or_mem ha with rfl | ha'
      · exact ⟨actor, hmem, rfl, rfl⟩
      · exact ⟨a, ha', rfl, rfl⟩
    · intro a ha
      exact ⟨a, ha, rfl, rfl⟩

/-- **`MailboxBounded` preservation** (ADR-035): a step preserves the
mailbox-boundedness invariant. The step replaces one actor's state
expression; that actor's mailbox and capacity move verbatim, and so
does every other actor's — the invariant carries over the round-robin
unchanged, the twin of `WFActors` preservation. -/
theorem stepActor_preserves_bounded (system : ActorSystem) (fuel turn : Nat)
    (heap : Heap) (stack : Stack) (h : MailboxBounded system) :
    MailboxBounded (stepActor fuel system turn heap stack).2.1 := by
  unfold stepActor
  split
  · intro a ha
    exact h a ha
  · rename_i actor heq
    obtain ⟨hi, hget⟩ := List.getElem?_eq_some_iff.mp heq
    have hmem : actor ∈ system.actors := by
      obtain ⟨_, hget⟩ := List.getElem?_eq_some_iff.mp heq
      exact hget ▸ List.getElem_mem hi
    split
    · rename_i v heq2
      have hmem : actor ∈ system.actors := by
        obtain ⟨_, hget⟩ := List.getElem?_eq_some_iff.mp heq
        exact hget ▸ List.getElem_mem hi
      intro a ha
      rcases mem_set_eq_or_mem ha with rfl | ha'
      · -- the replaced actor: mailbox and cap verbatim from the old
        -- occupant, whose mailbox respected its own capacity
        have hold : (system.actors[turn % system.actors.length]'hi).mailbox.length ≤
            (system.actors[turn % system.actors.length]'hi).cap := by
          rw [hget]
          exact h actor (hget ▸ List.getElem_mem hi)
        rw [hget] at hold
        exact hold
      · exact h a ha'
    · exact h

/-- **Mailbox-lookup preservation, the strong form**: replacing the
occupant at position `i` with an actor carrying the same id and the
same mailbox leaves every per-id mailbox lookup unchanged. The
find-scan's decisions are driven by the ids, and the id at position
`i` is unchanged — so the found position is unchanged, and its
mailbox is the replacement's, which equals the original occupant's
(`hmb`). -/
theorem find?_set_mailbox {l : List Actor} {i : Nat} {a : Actor}
    (hi : i < l.length) (hid : a.id = (l[i]'hi).id)
    (hmb : a.mailbox = (l[i]'hi).mailbox) (aid : Nat) :
    Option.map Actor.mailbox ((l.set i a).find? (fun x => x.id == aid)) =
    Option.map Actor.mailbox (l.find? (fun x => x.id == aid)) := by
  induction l generalizing i with
  | nil => exact absurd hi (by simp)
  | cons x xs ih =>
      cases i with
      | zero =>
          have hid0 : a.id = x.id := hid
          have hmb0 : a.mailbox = x.mailbox := hmb
          simp only [List.set_cons_zero, List.find?_cons]
          rw [congrArg (fun id => id == aid) hid0]
          cases hp : (x.id == aid) with
          | true => simp [hmb0]
          | false => rfl
      | succ n =>
          have hi' : n < (xs.set n a).length := by
            rw [List.length_set]
            exact Nat.lt_of_succ_lt_succ hi
          simp only [List.set_cons_succ, List.find?_cons]
          cases hp : (x.id == aid) with
          | true => simp only [hp, decide_eq_true_eq, Option.map_some]
          | false =>
              simp only [hp, decide_eq_false_iff_not, Option.map_none]
              have hi'' : n < xs.length := by
                rw [← List.length_set (as := xs) (i := n) (a := a)]
                exact hi'
              exact ih hi'' hid hmb

/-- **Mailbox-lookup preservation** (the strong form of
`stepActor_preserves_mailboxes`): stepping the system leaves every
per-id mailbox lookup identical — a step evaluates state expressions
and nothing else; the mailbox any id resolves to moves verbatim. -/
theorem stepActor_preserves_mailbox_lookup (system : ActorSystem)
    (fuel turn : Nat) (heap : Heap) (stack : Stack) (aid : Nat) :
    Option.map Actor.mailbox
      ((stepActor fuel system turn heap stack).2.1.actors.find?
        (fun a => a.id == aid)) =
    Option.map Actor.mailbox
      (system.actors.find? (fun a => a.id == aid)) := by
  unfold stepActor
  split
  · simp
  · rename_i actor heq
    obtain ⟨hi, hget⟩ := List.getElem?_eq_some_iff.mp heq
    split
    · rename_i v heq2
      exact find?_set_mailbox hi
        (show ({ actor with state := v } : Actor).id =
          (system.actors[turn % system.actors.length]'hi).id from
          by rw [hget])
        (show ({ actor with state := v } : Actor).mailbox =
          (system.actors[turn % system.actors.length]'hi).mailbox from
          by rw [hget])
        aid
    · simp

/-! ## The actor-statement fragment (S16 remainder) -/

/-- **`ActorStmts`** — the actor-state fragment: expressions whose
evaluation cannot fail. v1 admits exactly

* literals (`.lit v` — values are total),
* lambdas (`.lam n body` — closures are values),
* the `none` value,
* blocks of fragment members (sequencing totals),

each a constructor whose `evalWithFuel` arm cannot refuse. The
predicate grows by new constructors beside the old ones (the D-4
contract); operator trees and the mailbox primitives (`send`/`recv`)
join when the fragment grows value-typed constructors and the
send/recv discipline is designed (the ADR-034 B-queue's design ask). -/
inductive ActorStmts : Expr → Prop where
  | litV (v : Morph.Core.Value) : ActorStmts (.lit v)
  | lamV (n : Nat) (body : Expr) : ActorStmts (.lam n body)
  | noneV : ActorStmts .none_
  | blockV (es : List Expr) (hall : ∀ e ∈ es, ActorStmts e) :
      ActorStmts (.block es)

/-- The fuel a fragment member needs: literals, closures, and `none`
evaluate in one step; a block costs one step past its members' costs
(the runner computes the bound directly). -/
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

/-- **Fragment totality** (the S16 exit shape): a member evaluates to
some value under any fuel at least its computed cost, in any context.
This is the property the D4-adjacent mailbox-boundedness argument
consumes — a fragment actor's scheduled step always makes progress. -/
theorem actorStmts_eval_some (e : Expr) (h : ActorStmts e) (ctx : Context) :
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
      cases fuel with
      | zero => omega
      | succ fuel' =>
          obtain ⟨vs, hmap⟩ := evalWithFuel_mapM_some (fun e he =>
            ih e he fuel' (by
              have h1 : ActorStmtsFuel e + 1 ≤
                es.foldr (fun a acc => max (ActorStmtsFuel a + 1) acc) 1 :=
                ActorStmtsFuel_le_block he
              have := hf
              omega))
          cases hvs' : vs with
          | nil => exact ⟨.lit .unit, by simp [evalWithFuel, hmap, hvs']⟩
          | cons v0 rest =>
              exact ⟨vs.getLast!, by simp [evalWithFuel, hmap, hvs']⟩

/-- **The strengthened `actors_progress`** (ADR-034's restatement over
the fragment): a system whose every actor's state is in the fragment —
with the scheduler's fuel at least each scheduled state's cost — never
steps to `.stuck`; the progress witness is never needed. -/
theorem stepActor_stepped_of_fragment (system : ActorSystem) (fuel turn : Nat)
    (heap : Heap) (stack : Stack)
    (hall : ∀ a ∈ system.actors, ActorStmts a.state)
    (hcost : ∀ a ∈ system.actors, ActorStmtsFuel a.state ≤ fuel) :
    (stepActor fuel system turn heap stack).1 = .stepped := by
  unfold stepActor
  cases hidx : system.actors[turn % system.actors.length]? with
  | none => rfl
  | some actor =>
      have hmem : actor ∈ system.actors := by
        obtain ⟨hi, hget⟩ := List.getElem?_eq_some_iff.mp hidx
        exact hget ▸ List.getElem_mem hi
      obtain ⟨v, hv⟩ := actorStmts_eval_some actor.state (hall actor hmem)
        Context.empty fuel (hcost actor hmem)
      simp [hv]

/-! ## Fragment pins -/

/-- A literal is in the fragment and evaluates at its cost. -/
example : ActorStmts (.lit (.int 3)) := .litV _

example : ∃ v, Morph.Executable.evalWithFuel 256 Morph.Executable.Context.empty
    (.lit (.int 3)) = some v :=
  actorStmts_eval_some _ (.litV _) _ 256 (by simp [ActorStmtsFuel])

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
  actorStmts_eval_some _ (.blockV _ twoLitBlock) _ 2 (by simp [ActorStmtsFuel])

/-- A free variable is NOT in the fragment — the executable
counterexample: it sticks, with the witness `actors_progress` names. -/
example (x : String) : ¬ ActorStmts (.fvar x) := by intro h; cases h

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

/-- An unbound variable sticks — with a witness naming the actor. -/
private def aFvar : Actor := { id := 0, state := .fvar "x", mailbox := [], cap := 4 }

private def sysFvar : ActorSystem := { actors := [aFvar], nextId := 1 }

example : (stepActor 256 sysFvar 0 [] []).1 = .stuck := rfl

example : Nonempty (DeadlockWitness sysFvar 256 0) :=
  ⟨⟨aFvar, 0, rfl, rfl, rfl⟩⟩

/-- Fuel exhaustion is `stuck`, witnessed the same way. -/
example : Nonempty (DeadlockWitness sysFvar 0 0) :=
  ⟨⟨aFvar, 0, rfl, rfl, rfl⟩⟩

end Morph.ActorProgress
