/- Copyright 2024-2025 The Morph Project Authors
SPDX-License-Identifier: Apache-2.0 -/

import Morph.ActorStore
import Morph.Proofs.Memory.Safety

/-!
# Store invariants for the actor step

The `HeapSafe`/`IdsFresh`/`RightsMono` preservation theorems, moved out
of `Morph.ActorStore` so the production module no longer imports the
Memory proof layer. LEAN-PKG LP-9.
-/

namespace Morph.ActorStore

open Morph.Runtime Morph.Executable Morph.Syntax Morph.ActorProgress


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
