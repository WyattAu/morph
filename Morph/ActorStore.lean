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
theorem stepActorStore_preserves_bounded_of_pure (system : ActorSystem) (fuel turn : Nat)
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

/-- A send-dispatch success over the store is a gated `trySend` on the
consuming set: the operands evaluated store-aware (the target as a natural
integer literal), and the append landed. -/
theorem sendDispatchStore_success (fuel : Nat) (ctx : Morph.Executable.Context)
    (system : ActorSystem) (i : Nat) (actor : Actor) (mailbox : List Expr)
    (te me : Expr) (store : Memory) (system' : ActorSystem) (store' : Memory)
    (h : sendDispatchStore fuel ctx system i actor mailbox te me store =
      some (system', store')) :
    ∃ (t : Nat) (m : Expr) (store1 store2 : Memory),
      Morph.StoreEval.evalStore fuel store ctx te =
        some (.lit (.int (.ofNat t)), store1) ∧
      Morph.StoreEval.evalStore fuel store1 ctx me = some (m, store2) ∧
      trySend { system with
          actors := system.actors.set i
            { actor with mailbox := mailbox } } t m = some system' ∧
      store' = store2 := by
  unfold sendDispatchStore at h
  cases h1 : Morph.StoreEval.evalStore fuel store ctx te with
  | none => simp only [h1] at h; cases h
  | some vm =>
      obtain ⟨v, store1⟩ := vm
      cases v with
      | lit val =>
          cases val with
          | int n =>
              cases n with
              | ofNat t =>
                  cases h2 : Morph.StoreEval.evalStore fuel store1 ctx me with
                  | none => simp only [h1, h2] at h; cases h
                  | some mm =>
                      obtain ⟨m, store2⟩ := mm
                      cases h3 : trySend { system with
                          actors := system.actors.set i
                            { actor with mailbox := mailbox } } t m with
                      | none => simp only [h1, h2, h3] at h; cases h
                      | some sys' =>
                          simp only [h1, h2, h3, Option.map_some] at h
                          injection h with h4
                          injection h4 with h5 h6
                          exact ⟨t, m, store1, store2, rfl, h2, by rw [← h5]; exact h3, h6.symm⟩
              | negSucc _ => simp only [h1] at h; cases h
          | _ => simp only [h1] at h; cases h
      | _ => simp only [h1] at h; cases h

/-- **The dispatch keeps the store invariants** (M11): with fragment
operands, a successful send dispatch returns a `HeapSafe` store that keeps
the cursor invariant and only attenuates rights — the operand fragment's
store facts. -/
theorem sendDispatchStore_store (fuel : Nat) (ctx : Morph.Executable.Context)
    (system : ActorSystem) (i : Nat) (actor : Actor) (mailbox : List Expr)
    (te me : Expr) (store : Memory) (system' : ActorSystem) (store' : Memory)
    (hsafe : Memory.HeapSafe store) (hfresh : Morph.StoreEval.IdsFresh store)
    (hte : Morph.StoreEval.RefStmts te) (hme : Morph.StoreEval.RefStmts me)
    (h : sendDispatchStore fuel ctx system i actor mailbox te me store =
      some (system', store')) :
    Memory.HeapSafe store' ∧ Morph.StoreEval.IdsFresh store' ∧
      Morph.StoreEval.RightsMono store store' := by
  obtain ⟨t, m, store1, store2, h1, h2, _, hstore⟩ :=
    sendDispatchStore_success fuel ctx system i actor mailbox te me store
      system' store' h
  subst hstore
  obtain ⟨hf1, hr1⟩ :=
    Morph.StoreEval.evalStore_rights_mono fuel store ctx te hte hfresh _ store1 h1
  obtain ⟨hf2, hr2⟩ :=
    Morph.StoreEval.evalStore_rights_mono fuel store1 ctx me hme hf1 _ store' h2
  have hs1 :=
    Morph.Proofs.Memory.evalStore_heapSafe fuel store ctx te hte hsafe _ store1 h1
  have hs2 :=
    Morph.Proofs.Memory.evalStore_heapSafe fuel store1 ctx me hme hs1 _ store' h2
  exact ⟨hs2, hf2, Morph.StoreEval.RightsMono.trans hr1 hr2⟩

/-- **`WFActors` preservation** on the store-threaded step: a step keeps
the ids distinct (the set update keeps the id map, `trySend` keeps it). -/
theorem stepActorStore_preserves_WFActors (system : ActorSystem) (fuel turn : Nat)
    (store : Memory) (h : WFActors system) :
    WFActors (stepActorStore fuel system turn store).2.1 := by
  unfold stepActorStore stepStateStore WFActors
  cases hidx : system.actors[turn % system.actors.length]? with
  | none => exact h
  | some actor =>
      dsimp only
      obtain ⟨hi, hget⟩ := List.getElem?_eq_some_iff.mp hidx
      cases hmb : actor.mailbox with
      | nil =>
          dsimp only
          cases hso : sendOperands? actor.state with
          | none =>
              dsimp only
              cases hval : Morph.StoreEval.evalStore fuel store
                  Morph.Executable.Context.empty actor.state with
              | some vm =>
                  obtain ⟨v, store1⟩ := vm
                  dsimp only
                  rw [ids_map_set_eq system.actors
                    { actor with state := v, mailbox := ([] : List Expr) }
                    (turn % system.actors.length) hi (by rw [hget])]
                  exact h
              | none => exact h
          | some p =>
              obtain ⟨te, me⟩ := p
              dsimp only
              cases hsd : sendDispatchStore fuel Morph.Executable.Context.empty system
                  (turn % system.actors.length) actor ([] : List Expr) te me store with
              | some ss =>
                  obtain ⟨system', store'⟩ := ss
                  dsimp only
                  obtain ⟨t, m, store1, store2, hv1, hv2, hts, hstore⟩ :=
                    sendDispatchStore_success fuel Morph.Executable.Context.empty
                      system (turn % system.actors.length) actor ([] : List Expr)
                      te me store system' store' hsd
                  rw [← trySend_success_ids _ _ _ _ hts,
                    ids_map_set_eq system.actors
                      { actor with mailbox := ([] : List Expr) }
                      (turn % system.actors.length) hi (by rw [hget])]
                  exact h
              | none => exact h
      | cons msg tail =>
          dsimp only
          cases hso : sendOperands? actor.state with
          | none =>
              dsimp only
              cases hval : Morph.StoreEval.evalStore fuel store
                  { Morph.Executable.Context.empty with fvs := [("msg", msg)] }
                  actor.state with
              | some vm =>
                  obtain ⟨v, store1⟩ := vm
                  dsimp only
                  rw [ids_map_set_eq system.actors
                    { actor with state := v, mailbox := tail }
                    (turn % system.actors.length) hi (by rw [hget])]
                  exact h
              | none => exact h
          | some p =>
              obtain ⟨te, me⟩ := p
              dsimp only
              cases hsd : sendDispatchStore fuel
                  { Morph.Executable.Context.empty with fvs := [("msg", msg)] }
                  system (turn % system.actors.length) actor tail te me store with
              | some ss =>
                  obtain ⟨system', store'⟩ := ss
                  dsimp only
                  obtain ⟨t, m, store1, store2, hv1, hv2, hts, hstore⟩ :=
                    sendDispatchStore_success fuel
                      { Morph.Executable.Context.empty with fvs := [("msg", msg)] }
                      system (turn % system.actors.length) actor tail te me store
                      system' store' hsd
                  rw [← trySend_success_ids _ _ _ _ hts,
                    ids_map_set_eq system.actors
                      { actor with mailbox := tail }
                      (turn % system.actors.length) hi (by rw [hget])]
                  exact h
              | none => exact h

theorem stepActorStore_preserves_mailboxes (system : ActorSystem) (fuel turn : Nat)
    (store : Memory) :
    ∀ a ∈ (stepActorStore fuel system turn store).2.1.actors,
      ∃ a₀ ∈ system.actors, a.id = a₀.id ∧
        (a.mailbox = a₀.mailbox ∨ a.mailbox = a₀.mailbox.drop 1 ∨
         ∃ m' : Expr, a.mailbox = a₀.mailbox ++ [m'] ∨
           a.mailbox = a₀.mailbox.drop 1 ++ [m']) := by
  unfold stepActorStore stepStateStore
  cases hidx : system.actors[turn % system.actors.length]? with
  | none =>
      dsimp only
      intro a ha
      exact ⟨a, ha, rfl, Or.inl rfl⟩
  | some actor =>
      dsimp only
      obtain ⟨hi, hget⟩ := List.getElem?_eq_some_iff.mp hidx
      have hmem : actor ∈ system.actors := hget ▸ List.getElem_mem hi
      cases hmb : actor.mailbox with
      | nil =>
          dsimp only
          cases hso : sendOperands? actor.state with
          | none =>
              dsimp only
              cases hval : Morph.StoreEval.evalStore fuel store
                  Morph.Executable.Context.empty actor.state with
              | some vm =>
                  dsimp only
                  obtain ⟨v, store1⟩ := vm
                  intro a ha
                  rcases mem_set_eq_or_mem ha with rfl | ha'
                  · exact ⟨actor, hmem, rfl, Or.inl (by simp [hmb])⟩
                  · exact ⟨a, ha', rfl, Or.inl rfl⟩
              | none =>
                  dsimp only
                  intro a ha
                  exact ⟨a, ha, rfl, Or.inl rfl⟩
          | some p =>
              dsimp only
              obtain ⟨te, me⟩ := p
              cases hsd : sendDispatchStore fuel Morph.Executable.Context.empty system
                  (turn % system.actors.length) actor ([] : List Expr) te me store with
              | some ss =>
                  dsimp only
                  obtain ⟨system', store'⟩ := ss
                  dsimp only
                  obtain ⟨t, m, store1, store2, hv1, hv2, hts, hstore⟩ :=
                    sendDispatchStore_success fuel Morph.Executable.Context.empty
                      system (turn % system.actors.length) actor ([] : List Expr)
                      te me store system' store' hsd
                  intro a ha
                  obtain ⟨a₁, ha₁, haid, hmbx⟩ :=
                    trySend_success_mailboxes _ _ _ _ hts a ha
                  rcases mem_set_eq_or_mem ha₁ with rfl | ha''
                  · rcases hmbx with hmbx | hmbx
                    · exact ⟨actor, hmem, by rw [haid],
                      Or.inl (by simp [hmbx, hmb])⟩
                    · exact ⟨actor, hmem, by rw [haid],
                      Or.inr (Or.inr ⟨m, Or.inl (by simp [hmbx, hmb])⟩)⟩
                  · rcases hmbx with hmbx | hmbx
                    · exact ⟨a₁, ha'', haid, Or.inl hmbx⟩
                    · exact ⟨a₁, ha'', haid,
                      Or.inr (Or.inr ⟨m, Or.inl hmbx⟩)⟩
              | none =>
                  dsimp only
                  intro a ha
                  exact ⟨a, ha, rfl, Or.inl rfl⟩
      | cons msg tail =>
          dsimp only
          cases hso : sendOperands? actor.state with
          | none =>
              dsimp only
              cases hval : Morph.StoreEval.evalStore fuel store
                  { Morph.Executable.Context.empty with fvs := [("msg", msg)] }
                  actor.state with
              | some vm =>
                  dsimp only
                  obtain ⟨v, store1⟩ := vm
                  intro a ha
                  rcases mem_set_eq_or_mem ha with rfl | ha'
                  · refine ⟨actor, hmem, rfl, Or.inr (Or.inl ?_)⟩
                    simp [hmb]
                  · exact ⟨a, ha', rfl, Or.inl rfl⟩
              | none =>
                  dsimp only
                  intro a ha
                  exact ⟨a, ha, rfl, Or.inl rfl⟩
          | some p =>
              dsimp only
              obtain ⟨te, me⟩ := p
              cases hsd : sendDispatchStore fuel
                  { Morph.Executable.Context.empty with fvs := [("msg", msg)] }
                  system (turn % system.actors.length) actor tail te me store with
              | some ss =>
                  dsimp only
                  obtain ⟨system', store'⟩ := ss
                  dsimp only
                  obtain ⟨t, m, store1, store2, hv1, hv2, hts, hstore⟩ :=
                    sendDispatchStore_success fuel
                      { Morph.Executable.Context.empty with fvs := [("msg", msg)] }
                      system (turn % system.actors.length) actor tail te me store
                      system' store' hsd
                  intro a ha
                  obtain ⟨a₁, ha₁, haid, hmbx⟩ :=
                    trySend_success_mailboxes _ _ _ _ hts a ha
                  rcases mem_set_eq_or_mem ha₁ with rfl | ha''
                  · rcases hmbx with hmbx | hmbx
                    · exact ⟨actor, hmem, by rw [haid],
                      Or.inr (Or.inl (by simp [hmb, hmbx]))⟩
                    · exact ⟨actor, hmem, by rw [haid],
                      Or.inr (Or.inr ⟨m, by simp [hmbx, hmb]⟩)⟩
                  · rcases hmbx with hmbx | hmbx
                    · exact ⟨a₁, ha'', haid, Or.inl hmbx⟩
                    · exact ⟨a₁, ha'', haid,
                      Or.inr (Or.inr ⟨m, Or.inl hmbx⟩)⟩
              | none =>
                  dsimp only
                  intro a ha
                  exact ⟨a, ha, rfl, Or.inl rfl⟩

/-- **`MailboxBounded` preservation on the store-threaded step**
(ADR-035): the kept mailbox is the actor's own or its tail (a shrink), the
send's append goes through the capacity gate, and the refusals return the
input verbatim. The store threads along. -/
theorem stepActorStore_preserves_bounded (system : ActorSystem) (fuel turn : Nat)
    (store : Memory) (h : MailboxBounded system)
    (hnd : WFActors system) :
    MailboxBounded (stepActorStore fuel system turn store).2.1 := by
  unfold stepActorStore stepStateStore MailboxBounded
  cases hidx : system.actors[turn % system.actors.length]? with
  | none =>
      intro a ha
      exact h a ha
  | some actor =>
      dsimp only
      obtain ⟨hi, hget⟩ := List.getElem?_eq_some_iff.mp hidx
      have hmem : actor ∈ system.actors := by
        obtain ⟨_, hget⟩ := List.getElem?_eq_some_iff.mp hidx
        exact hget ▸ List.getElem_mem hi
      cases hmb : actor.mailbox with
      | nil =>
          dsimp only
          cases hso : sendOperands? actor.state with
          | none =>
              dsimp only
              cases hval : Morph.StoreEval.evalStore fuel store
                  Morph.Executable.Context.empty actor.state with
              | some vm =>
                  obtain ⟨v, store1⟩ := vm
                  dsimp only
                  intro a ha
                  rcases mem_set_eq_or_mem ha with rfl | ha'
                  · have h' := h actor hmem
                    rw [hmb] at h'
                    exact h'
                  · exact h a ha'
              | none =>
                  intro a ha
                  exact h a ha
          | some p =>
              obtain ⟨te, me⟩ := p
              dsimp only
              cases hsd : sendDispatchStore fuel Morph.Executable.Context.empty system
                  (turn % system.actors.length) actor ([] : List Expr) te me store with
              | some ss =>
                  obtain ⟨system', store'⟩ := ss
                  dsimp only
                  have hset := setMailbox_bounded system
                    (turn % system.actors.length) actor ([] : List Expr)
                    (by simp) h
                  have hsetnd := setIds_nodup system
                    (turn % system.actors.length)
                    { actor with mailbox := ([] : List Expr) } hi
                    (by rw [hget]) hnd
                  obtain ⟨t, m, store1, store2, hv1, hv2, hts, hstore⟩ :=
                    sendDispatchStore_success fuel Morph.Executable.Context.empty
                      system (turn % system.actors.length) actor ([] : List Expr)
                      te me store system' store' hsd
                  exact trySend_success_bounded _ _ _ hsetnd hset _ hts
              | none =>
                  intro a ha
                  exact h a ha
      | cons msg tail =>
          dsimp only
          cases hso : sendOperands? actor.state with
          | none =>
              dsimp only
              cases hval : Morph.StoreEval.evalStore fuel store
                  { Morph.Executable.Context.empty with fvs := [("msg", msg)] }
                  actor.state with
              | some vm =>
                  obtain ⟨v, store1⟩ := vm
                  dsimp only
                  intro a ha
                  rcases mem_set_eq_or_mem ha with rfl | ha'
                  · have h1 : actor.mailbox.length ≤ actor.cap := h actor hmem
                    rw [hmb] at h1
                    simp at h1
                    show tail.length ≤ actor.cap
                    omega
                  · exact h a ha'
              | none =>
                  intro a ha
                  exact h a ha
          | some p =>
              obtain ⟨te, me⟩ := p
              dsimp only
              cases hsd : sendDispatchStore fuel
                  { Morph.Executable.Context.empty with fvs := [("msg", msg)] }
                  system (turn % system.actors.length) actor tail te me store with
              | some ss =>
                  obtain ⟨system', store'⟩ := ss
                  dsimp only
                  have h1 : actor.mailbox.length ≤ actor.cap := h actor hmem
                  rw [hmb] at h1
                  simp at h1
                  have hmb' : tail.length ≤ actor.cap := by omega
                  have hset := setMailbox_bounded system
                    (turn % system.actors.length) actor tail hmb' h
                  have hsetnd := setIds_nodup system
                    (turn % system.actors.length)
                    { actor with mailbox := tail } hi
                    (by rw [hget]) hnd
                  obtain ⟨t, m, store1, store2, hv1, hv2, hts, hstore⟩ :=
                    sendDispatchStore_success fuel
                      { Morph.Executable.Context.empty with fvs := [("msg", msg)] }
                      system (turn % system.actors.length) actor tail te me store
                      system' store' hsd
                  exact trySend_success_bounded _ _ _ hsetnd hset _ hts
              | none =>
                  intro a ha
                  exact h a ha

/-- The stuck-step shape on the store-threaded step: a stuck outcome is
the system and the store verbatim (the D4 bridge's foundation). -/
theorem stepActorStore_stuck_eq (system : ActorSystem) (fuel turn : Nat)
    (store : Memory)
    (h : (stepActorStore fuel system turn store).1 = .stuck) :
    stepActorStore fuel system turn store = (.stuck, system, store) := by
  unfold stepActorStore stepStateStore at h ⊢
  cases hidx : system.actors[turn % system.actors.length]? with
  | none => simp only [hidx] at h; simp at h
  | some actor =>
      simp only [hidx] at h ⊢
      cases hmb : actor.mailbox with
      | nil =>
          simp only [hmb] at h ⊢
          cases hsop : sendOperands? actor.state with
          | none =>
              simp only [hsop] at h ⊢
              cases hval : Morph.StoreEval.evalStore fuel store
                  Morph.Executable.Context.empty actor.state with
              | none => rfl
              | some vm => obtain ⟨v, store1⟩ := vm; simp only [hval] at h; simp at h
          | some p =>
              obtain ⟨te, me⟩ := p
              simp only [hsop] at h ⊢
              cases hsd : sendDispatchStore fuel Morph.Executable.Context.empty system
                  (turn % system.actors.length) actor ([] : List Expr) te me store with
              | none => rfl
              | some ss => obtain ⟨system', store'⟩ := ss; simp only [hsd] at h; simp at h
      | cons msg tail =>
          simp only [hmb] at h ⊢
          cases hsop : sendOperands? actor.state with
          | none =>
              simp only [hsop] at h ⊢
              cases hval : Morph.StoreEval.evalStore fuel store
                  { Morph.Executable.Context.empty with fvs := [("msg", msg)] }
                  actor.state with
              | none => rfl
              | some vm => obtain ⟨v, store1⟩ := vm; simp only [hval] at h; simp at h
          | some p =>
              obtain ⟨te, me⟩ := p
              simp only [hsop] at h ⊢
              cases hsd : sendDispatchStore fuel
                  { Morph.Executable.Context.empty with fvs := [("msg", msg)] }
                  system (turn % system.actors.length) actor tail te me store with
              | none => rfl
              | some ss => obtain ⟨system', store'⟩ := ss; simp only [hsd] at h; simp at h

/-! ## The D4 witness over the store -/

/-- The send-dispatch refusal over the store (ADR-036/ADR-039): the state
is the send head-pattern and the store-aware dispatch refused — an
operand failed to evaluate or type, or the capacity gate refused the
append. -/
def SendRefusalStore (fuel : Nat) (ctx : Morph.Executable.Context)
    (system : ActorSystem) (i : Nat) (actor : Actor) (mailbox : List Expr)
    (store : Memory) : Prop :=
  ∃ te me, actor.state = .app (.fvar "send") [te, me] ∧
    sendDispatchStore fuel ctx system i actor mailbox te me store = none

/-- A stuck store step is witnessed by the scheduled actor: it exists in
the pool at the round-robin position, and its step refused — either the
state expression failed under the store-aware evaluator in the step's
evaluation context (the delivered message bound as `"msg"` when the
mailbox is nonempty, the empty context otherwise), or the send-request's
store dispatch was refused (an operand's evaluation or typing, or the
capacity gate). This is the store analogue of `DeadlockWitness`: the
store's refusal reasons are the operand evaluations, so the witness
carries the store it was observed at. -/
inductive DeadlockWitnessStore (system : ActorSystem) (fuel turn : Nat)
    (store : Memory) where
  | unevaluable (actor : Actor) (atIdx : Nat)
      (scheduled : system.actors[atIdx]? = some actor)
      (scheduledIdx : atIdx = turn % system.actors.length)
      (ctx : Morph.Executable.Context)
      (hfail : Morph.StoreEval.evalStore fuel store ctx actor.state = none)
  | refusedSend (actor : Actor) (atIdx : Nat) (mailbox : List Expr)
      (scheduled : system.actors[atIdx]? = some actor)
      (scheduledIdx : atIdx = turn % system.actors.length)
      (ctx : Morph.Executable.Context)
      (hrefuse : SendRefusalStore fuel ctx system atIdx actor mailbox store)

/-- **A stuck store step is witnessed** (the D4 statement on the
store-threaded pump): no `WFActors` hypothesis is needed — a stuck step
names the scheduled actor, its evaluation context, its store, and its
refusal. -/
theorem actors_progress_store (system : ActorSystem) (fuel turn : Nat)
    (store : Memory) :
    stepActorStore fuel system turn store = (.stuck, system, store) →
    Nonempty (DeadlockWitnessStore system fuel turn store) := by
  unfold stepActorStore stepStateStore
  cases hidx : system.actors[turn % system.actors.length]? with
  | none => intro heq; simp at heq
  | some actor =>
      dsimp only
      cases hmb : actor.mailbox with
      | nil =>
          cases hso : sendOperands? actor.state with
          | none =>
              dsimp only
              cases hval : Morph.StoreEval.evalStore fuel store
                  Morph.Executable.Context.empty actor.state with
              | some v => intro heq; simp at heq
              | none =>
                  intro heq
                  exact ⟨.unevaluable actor (turn % system.actors.length)
                    hidx rfl Morph.Executable.Context.empty hval⟩
          | some p =>
              obtain ⟨te, me⟩ := p
              dsimp only
              cases hsd : sendDispatchStore fuel Morph.Executable.Context.empty
                  system (turn % system.actors.length) actor ([] : List Expr)
                  te me store with
              | some s' => intro heq; simp at heq
              | none =>
                  intro heq
                  exact ⟨.refusedSend actor (turn % system.actors.length)
                    ([] : List Expr) hidx rfl Morph.Executable.Context.empty
                    ⟨te, me, sendOperands?_some_form hso, hsd⟩⟩
      | cons msg tail =>
          dsimp only
          cases hso : sendOperands? actor.state with
          | none =>
              dsimp only
              cases hval : Morph.StoreEval.evalStore fuel store
                  { Morph.Executable.Context.empty with
                    fvs := [("msg", msg)] } actor.state with
              | some v => intro heq; simp at heq
              | none =>
                  intro heq
                  exact ⟨.unevaluable actor (turn % system.actors.length)
                    hidx rfl
                    { Morph.Executable.Context.empty with
                      fvs := [("msg", msg)] } hval⟩
          | some p =>
              obtain ⟨te, me⟩ := p
              dsimp only
              cases hsd : sendDispatchStore fuel
                  { Morph.Executable.Context.empty with
                    fvs := [("msg", msg)] }
                  system (turn % system.actors.length) actor tail te me store with
              | some s' => intro heq; simp at heq
              | none =>
                  intro heq
                  exact ⟨.refusedSend actor (turn % system.actors.length)
                    tail hidx rfl
                    { Morph.Executable.Context.empty with
                      fvs := [("msg", msg)] }
                    ⟨te, me, sendOperands?_some_form hso, hsd⟩⟩

/-- A never-refusing state is not a send form. -/
theorem sendOperands?_neverRefuses {e : Expr}
    (h : Morph.StoreEval.NeverRefuses e) : sendOperands? e = none := by
  cases h <;> rfl

/-- **Progress** (M2): a system whose actor states are all in the
never-refusing fragment always steps (the empty pool included) — the store
evaluator cannot refuse and no state is a send form, so no stuck step can
exist. -/
theorem stepActorStore_progress (system : ActorSystem) (fuel turn : Nat)
    (store : Memory)
    (hval : ∀ a ∈ system.actors, Morph.StoreEval.NeverRefuses a.state) :
    (stepActorStore (fuel + 1) system turn store).1 = .stepped := by
  unfold stepActorStore stepStateStore
  cases hidx : system.actors[turn % system.actors.length]? with
  | none => rfl
  | some actor =>
      have ha := hval actor (List.mem_of_getElem? hidx)
      cases hmb : actor.mailbox with
      | nil =>
          simp only [hmb, sendOperands?_neverRefuses ha]
          obtain ⟨v, m', hv⟩ :=
            Morph.StoreEval.NeverRefuses.evalStore fuel store
              Morph.Executable.Context.empty actor.state ha
          simp only [hv]
      | cons msg tail =>
          simp only [hmb, sendOperands?_neverRefuses ha]
          obtain ⟨v, m', hv⟩ :=
            Morph.StoreEval.NeverRefuses.evalStore fuel store
              { Morph.Executable.Context.empty with fvs := [("msg", msg)] }
              actor.state ha
          simp only [hv]

/-- A deadlocked store system, the pump property. -/
def SystemDeadlockedStore (fuel : Nat) (system : ActorSystem)
    (store : Memory) : Prop :=
  ∀ turn : Nat, (stepActorStore fuel system turn store).1 = .stuck

/-- **The D3/D4 bridge over the store**: a deadlocked store system is
witnessed at every position — the store analogue of
`systemDeadlocked_witnessed`. -/
theorem systemDeadlocked_witnessed_store (fuel : Nat) (system : ActorSystem)
    (store : Memory) (h : SystemDeadlockedStore fuel system store)
    (turn : Nat) : Nonempty (DeadlockWitnessStore system fuel turn store) :=
  actors_progress_store system fuel turn store
    (stepActorStore_stuck_eq system fuel turn store (h turn))

end Morph.ActorStore
