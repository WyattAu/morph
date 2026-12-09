/- Copyright 2024-2025 The Morph Project Authors
SPDX-License-Identifier: Apache-2.0
-/

import Morph.Runtime
import Morph.StoreEval
import Morph.ActorProgress
import Morph.Proofs.Memory.Safety

/-!
# The store-threaded actor step (ADR-037's integration)

The actor step's evaluation arms run against the store authority
(`Memory`) instead of the pure evaluator, and the store threads through
the step:

* `sendDispatchStore` — the send-request dispatch over `evalStore`: the
  operands evaluate store-aware, then the gated append (`trySend`) is the
  system transition; the store is threaded through.
* `stepStateStore` — one scheduled actor's state step over the store.
* `stepActorStore` — the delivery pump over the store.

The bridge keeps every existing theorem's scope: for store-free states
(`hasRef = false`) the store-threaded step is the pure step
(`stepActor`) with the store threaded unchanged (`stepActorStore_eq_pure`),
so the mailbox invariants transfer by composition
(`stepActorStore_preserves_bounded`). The store side is proved directly:
a fragment-member step preserves `HeapSafe`, the cursor invariant, and
rights monotonicity (`stepActorStore_store`).
-/

namespace Morph.ActorStore

open Morph.Runtime Morph.Executable Morph.Syntax Morph.ActorProgress

/-! ## The definitions -/

/-- The send-dispatch over the store: the operands evaluate store-aware,
then `trySend` performs the gated append. `none` = refusal: an operand
failed to evaluate or type, or the gate refused. -/
def sendDispatchStore (fuel : Nat) (ctx : Morph.Executable.Context)
    (system : ActorSystem) (i : Nat) (actor : Actor) (mailbox : List Expr)
    (te me : Expr) (store : Memory) : Option (ActorSystem × Memory) :=
  match Morph.StoreEval.evalStore fuel store ctx te with
  | some (.lit (.int (.ofNat t)), store1) =>
      match Morph.StoreEval.evalStore fuel store1 ctx me with
      | some (m, store2) =>
          (trySend { system with
              actors := system.actors.set i
                { actor with mailbox := mailbox } } t m).map (·, store2)
      | none => none
  | _ => none

/-- One scheduled actor's state step over the store (the store analogue
of `stepState`): the send-request form is dispatched first; a refusal is
the stuck outcome with the store unchanged; any other expression
evaluates store-aware, recording the value as the actor's new state and
the resulting store. -/
def stepStateStore (fuel : Nat) (system : ActorSystem) (i : Nat) (actor : Actor)
    (ctx : Morph.Executable.Context) (mailbox : List Expr) (store : Memory) :
    ActorStepOutcome × ActorSystem × Memory :=
  match sendOperands? actor.state with
  | none =>
      match Morph.StoreEval.evalStore fuel store ctx actor.state with
      | some (v, store') =>
          (.stepped, { system with
              actors := system.actors.set i
                { actor with state := v, mailbox := mailbox } }, store')
      | none => (.stuck, system, store)
  | some (te, me) =>
      match sendDispatchStore fuel ctx system i actor mailbox te me store with
      | some (system', store') => (.stepped, system', store')
      | none => (.stuck, system, store)

/-- The delivery pump over the store (the store analogue of
`stepActor`): delivery binds the mailbox head as `"msg"`, autonomy runs in
the empty context, and the store threads through every arm. -/
def stepActorStore (fuel : Nat) (system : ActorSystem) (turn : Nat)
    (store : Memory) : ActorStepOutcome × ActorSystem × Memory :=
  match system.actors[turn % system.actors.length]? with
  | none => (.stepped, system, store)
  | some actor =>
      match actor.mailbox with
      | [] =>
          stepStateStore fuel system (turn % system.actors.length) actor
            Morph.Executable.Context.empty actor.mailbox store
      | msg :: tail =>
          stepStateStore fuel system (turn % system.actors.length) actor
            { Morph.Executable.Context.empty with fvs := [("msg", msg)] }
            tail store

/-! ## The bridge: the pure step is the store-free projection -/

/-- The send operands of a store-free state are store-free. -/
theorem sendOperands?_hasRef {e te me : Expr} (h : sendOperands? e = some (te, me))
    (hf : Morph.StoreEval.hasRef e = false) :
    Morph.StoreEval.hasRef te = false ∧ Morph.StoreEval.hasRef me = false := by
  unfold sendOperands? at h
  cases e with
  | app f args =>
      cases args with
      | nil => simp at h
      | cons te' rest =>
          cases rest with
          | nil => simp at h
          | cons me' rest' =>
              cases rest' with
              | nil =>
                  cases f with
                  | fvar name =>
                      have hf' : Morph.StoreEval.hasRef te' = false ∧
                          Morph.StoreEval.hasRef me' = false := by
                        simpa [Morph.StoreEval.hasRef, Morph.StoreEval.hasRefList] using hf
                      cases hc : (name == "send") with
                      | false => simp only [hc] at h; simp at h
                      | true =>
                          simp only [hc] at h
                          injection h with hpair
                          injection hpair with h1 h2
                          rw [h1, h2] at hf'
                          exact hf'
                  | _ => simp at h
              | cons _ _ => simp at h
  | _ => simp at h

/-- The send dispatch over the store projects to the pure dispatch, with
the store threaded unchanged (store-free operands). -/
theorem sendDispatchStore_eq_pure (fuel : Nat) (ctx : Morph.Executable.Context)
    (system : ActorSystem) (i : Nat) (actor : Actor) (mailbox : List Expr)
    (te me : Expr) (store : Memory)
    (h1 : Morph.StoreEval.hasRef te = false)
    (h2 : Morph.StoreEval.hasRef me = false) :
    sendDispatchStore fuel ctx system i actor mailbox te me store =
      (sendDispatch fuel ctx system i actor mailbox te me).map (·, store) := by
  unfold sendDispatchStore sendDispatch
  rw [Morph.StoreEval.evalStore_frame fuel store ctx te h1]
  cases Morph.Executable.evalWithFuel fuel ctx te with
  | none => rfl
  | some v =>
      cases v with
      | lit val =>
          cases val with
          | int i =>
              cases i with
              | ofNat n =>
                  simp only [Option.map_some]
                  rw [Morph.StoreEval.evalStore_frame fuel store ctx me h2]
                  cases Morph.Executable.evalWithFuel fuel ctx me with
                  | none => rfl
                  | some m =>
                      simp only [Option.map_some]
              | negSucc _ => rfl
          | _ => rfl
      | _ => rfl

/-- One state step: the store-threaded step is the pure step with the
store threaded unchanged, on store-free states. -/
theorem stepStateStore_eq_pure (fuel : Nat) (system : ActorSystem) (i : Nat)
    (actor : Actor) (ctx : Morph.Executable.Context) (mailbox : List Expr)
    (store : Memory) (heap : Heap) (stack : Stack)
    (hstate : Morph.StoreEval.hasRef actor.state = false) :
    stepStateStore fuel system i actor ctx mailbox store =
      (let r := stepState fuel system i actor ctx mailbox heap stack
       (r.1, r.2.1, store)) := by
  unfold stepStateStore stepState
  cases hs : sendOperands? actor.state with
  | none =>
      rw [Morph.StoreEval.evalStore_frame fuel store ctx actor.state hstate]
      cases Morph.Executable.evalWithFuel fuel ctx actor.state <;> rfl
  | some p =>
      obtain ⟨te, me⟩ := p
      dsimp only
      obtain ⟨h1, h2⟩ := sendOperands?_hasRef hs hstate
      rw [sendDispatchStore_eq_pure fuel ctx system i actor mailbox te me store h1 h2]
      cases sendDispatch fuel ctx system i actor mailbox te me <;> rfl

/-- The delivery pump: the store-threaded step is the pure step with the
store threaded unchanged, when every actor's state is store-free. -/
theorem stepActorStore_eq_pure (fuel : Nat) (system : ActorSystem) (turn : Nat)
    (store : Memory) (heap : Heap) (stack : Stack)
    (h : ∀ a ∈ system.actors, Morph.StoreEval.hasRef a.state = false) :
    stepActorStore fuel system turn store =
      (let r := stepActor fuel system turn heap stack
       (r.1, r.2.1, store)) := by
  unfold stepActorStore stepActor
  cases hidx : system.actors[turn % system.actors.length]? with
  | none => rfl
  | some actor =>
      have ha := h actor (List.mem_of_getElem? hidx)
      cases hmb : actor.mailbox with
      | nil =>
          simp only [hmb]
          exact stepStateStore_eq_pure fuel system (turn % system.actors.length)
            actor Morph.Executable.Context.empty [] store heap stack ha
      | cons msg tail =>
          simp only [hmb]
          exact stepStateStore_eq_pure fuel system (turn % system.actors.length)
            actor _ tail store heap stack ha

/-! ## Transfer: the existing mailbox invariants keep their scope -/

/-- The store-threaded step preserves mailbox boundedness (ADR-035) on
store-free states: the bridge composes with
`stepActor_preserves_bounded`. -/
theorem stepActorStore_preserves_bounded (system : ActorSystem) (fuel turn : Nat)
    (store : Memory) (heap : Heap) (stack : Stack)
    (h : MailboxBounded system) (hnd : WFActors system)
    (hpure : ∀ a ∈ system.actors, Morph.StoreEval.hasRef a.state = false) :
    MailboxBounded (stepActorStore fuel system turn store).2.1 := by
  rw [stepActorStore_eq_pure fuel system turn store heap stack hpure]
  exact stepActor_preserves_bounded system fuel turn heap stack h hnd

/-! ## The store side: a fragment step keeps the store invariants -/

/-- A send form is not a fragment member (it is an application). -/
theorem sendOperands?_none_of_refStmts {e : Expr}
    (h : Morph.StoreEval.RefStmts e) : sendOperands? e = none := by
  cases h <;> rfl

/-- **A state step keeps the store invariants** (projection form): for a
fragment-member state, the resulting store is `HeapSafe`, satisfies the
cursor invariant, and has only shrunk its rights. -/
theorem stepStateStore_store (fuel : Nat) (system : ActorSystem) (i : Nat)
    (actor : Actor) (ctx : Morph.Executable.Context) (mailbox : List Expr)
    (store : Memory) (hsafe : Memory.HeapSafe store)
    (hfresh : Morph.StoreEval.IdsFresh store)
    (hstate : Morph.StoreEval.RefStmts actor.state) :
    Memory.HeapSafe (stepStateStore fuel system i actor ctx mailbox store).2.2 ∧
      Morph.StoreEval.IdsFresh (stepStateStore fuel system i actor ctx mailbox store).2.2 ∧
      Morph.StoreEval.RightsMono store
        (stepStateStore fuel system i actor ctx mailbox store).2.2 := by
  unfold stepStateStore
  cases hs : sendOperands? actor.state with
  | some p =>
      rw [sendOperands?_none_of_refStmts hstate] at hs
      cases hs
  | none =>
      cases he : Morph.StoreEval.evalStore fuel store ctx actor.state with
      | none =>
          exact ⟨hsafe, hfresh, Morph.StoreEval.RightsMono.refl store⟩
      | some vm =>
          obtain ⟨v, store1⟩ := vm
          exact ⟨Morph.Proofs.Memory.evalStore_heapSafe fuel store ctx
              actor.state hstate hsafe v store1 he,
            (Morph.StoreEval.evalStore_rights_mono fuel store ctx actor.state
              hstate hfresh v store1 he).1,
            (Morph.StoreEval.evalStore_rights_mono fuel store ctx actor.state
              hstate hfresh v store1 he).2⟩

/-- A state step keeps the store invariants, transported to an equation's
outcome. -/
theorem stepStateStore_store_of_eq (fuel : Nat) (system : ActorSystem) (i : Nat)
    (actor : Actor) (ctx : Morph.Executable.Context) (mailbox : List Expr)
    (store : Memory) (hsafe : Memory.HeapSafe store)
    (hfresh : Morph.StoreEval.IdsFresh store)
    (hstate : Morph.StoreEval.RefStmts actor.state)
    (out : ActorStepOutcome) (system' : ActorSystem) (store' : Memory)
    (h : stepStateStore fuel system i actor ctx mailbox store = (out, system', store')) :
    Memory.HeapSafe store' ∧ Morph.StoreEval.IdsFresh store' ∧
      Morph.StoreEval.RightsMono store store' := by
  have hc := stepStateStore_store fuel system i actor ctx mailbox store hsafe hfresh hstate
  rw [h] at hc
  simpa using hc

/-- **The pump keeps the store invariants** (projection form): for a
system whose actor states are all fragment members. -/
theorem stepActorStore_store (fuel : Nat) (system : ActorSystem) (turn : Nat)
    (store : Memory) (hsafe : Memory.HeapSafe store)
    (hfresh : Morph.StoreEval.IdsFresh store)
    (hpure : ∀ a ∈ system.actors, Morph.StoreEval.RefStmts a.state) :
    Memory.HeapSafe (stepActorStore fuel system turn store).2.2 ∧
      Morph.StoreEval.IdsFresh (stepActorStore fuel system turn store).2.2 ∧
      Morph.StoreEval.RightsMono store (stepActorStore fuel system turn store).2.2 := by
  unfold stepActorStore
  cases hidx : system.actors[turn % system.actors.length]? with
  | none =>
      exact ⟨hsafe, hfresh, Morph.StoreEval.RightsMono.refl store⟩
  | some actor =>
      have ha := hpure actor (List.mem_of_getElem? hidx)
      cases hmb : actor.mailbox with
      | nil =>
          simp only [hmb]
          exact stepStateStore_store fuel system (turn % system.actors.length)
            actor Morph.Executable.Context.empty [] store hsafe hfresh ha
      | cons msg tail =>
          simp only [hmb]
          exact stepStateStore_store fuel system (turn % system.actors.length)
            actor _ tail store hsafe hfresh ha

/-- The pump keeps the store invariants, transported to an equation's
outcome. -/
theorem stepActorStore_store_of_eq (fuel : Nat) (system : ActorSystem) (turn : Nat)
    (store : Memory) (hsafe : Memory.HeapSafe store)
    (hfresh : Morph.StoreEval.IdsFresh store)
    (hpure : ∀ a ∈ system.actors, Morph.StoreEval.RefStmts a.state)
    (out : ActorStepOutcome) (system' : ActorSystem) (store' : Memory)
    (h : stepActorStore fuel system turn store = (out, system', store')) :
    Memory.HeapSafe store' ∧ Morph.StoreEval.IdsFresh store' ∧
      Morph.StoreEval.RightsMono store store' := by
  have hc := stepActorStore_store fuel system turn store hsafe hfresh hpure
  rw [h] at hc
  simpa using hc

end Morph.ActorStore
