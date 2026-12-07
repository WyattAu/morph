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

/-- The send-dispatch refusal (ADR-036): the state is the send
head-pattern and the dispatch refused — `sendDispatch` returned `none`
(the operands failed to evaluate or type, or the capacity gate refused
the append). The witness content for the send-dispatch's stuck leaf. -/
def SendRefusal (fuel : Nat) (ctx : Morph.Executable.Context)
    (system : ActorSystem) (i : Nat) (actor : Actor) (mailbox : List Expr) :
    Prop :=
  ∃ te me, actor.state = .app (.fvar "send") [te, me] ∧
    sendDispatch fuel ctx system i actor mailbox te me = none

/-- A stuck step is witnessed by the scheduled actor: it exists in the
pool at the round-robin position, and its step refused — either the
state expression failed to evaluate within the fuel budget in the
step's evaluation context (the delivered message bound as `"msg"` when
the mailbox is nonempty, the empty context otherwise — ADR-036's
delivery pump), or the send-request's dispatch was refused (ADR-036's
send-form; the capacity gate). -/
inductive DeadlockWitness (system : ActorSystem) (fuel turn : Nat) where
  | unevaluable (actor : Actor) (atIdx : Nat)
      (scheduled : system.actors[atIdx]? = some actor)
      (scheduledIdx : atIdx = turn % system.actors.length)
      (ctx : Morph.Executable.Context)
      (hfail : evalWithFuel fuel ctx actor.state = none)
  | refusedSend (actor : Actor) (atIdx : Nat) (mailbox : List Expr)
      (scheduled : system.actors[atIdx]? = some actor)
      (scheduledIdx : atIdx = turn % system.actors.length)
      (ctx : Morph.Executable.Context)
      (hrefuse : SendRefusal fuel ctx system atIdx actor mailbox)

/-- The full stuck-step shape (the tuple-form the D3/D4 bridge
composes): the outcome, the system, and the heap and stack threading,
all verbatim. -/
theorem stepActor_stuck_eq (system : ActorSystem) (fuel turn : Nat)
    (heap : Heap) (stack : Stack)
    (h : (stepActor fuel system turn heap stack).1 = .stuck) :
    stepActor fuel system turn heap stack = (.stuck, system, heap, stack) := by
  unfold stepActor stepState at h ⊢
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
              cases hval : Morph.Executable.evalWithFuel fuel
                  Morph.Executable.Context.empty actor.state with
              | none => rfl
              | some v => simp only [hval] at h; simp at h
          | some p =>
              obtain ⟨te, me⟩ := p
              simp only [hsop] at h ⊢
              cases hsd :
                  (sendDispatch fuel Morph.Executable.Context.empty system
                    (turn % system.actors.length) actor ([] : List Expr)
                    te me) with
              | none => rfl
              | some system' => simp only [hsd] at h; simp at h
      | cons msg tail =>
          simp only [hmb] at h ⊢
          cases hsop : sendOperands? actor.state with
          | none =>
              simp only [hsop] at h ⊢
              cases hval :
                  (Morph.Executable.evalWithFuel fuel
                    { Morph.Executable.Context.empty with
                      fvs := [("msg", msg)] } actor.state) with
              | none => rfl
              | some v => simp only [hval] at h; simp at h
          | some p =>
              obtain ⟨te, me⟩ := p
              simp only [hsop] at h ⊢
              cases hsd :
                  (sendDispatch fuel
                    { Morph.Executable.Context.empty with
                      fvs := [("msg", msg)] }
                    system (turn % system.actors.length) actor tail te me)
                  with
              | none => rfl
              | some system' => simp only [hsd] at h; simp at h

/-! ## Send-dispatch support (ADR-036's send-form) -/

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

/-- A decoded send-request's form: the expression IS the send
head-pattern with those operands. -/
theorem sendOperands?_some_form {e te me : Expr}
    (h : sendOperands? e = some (te, me)) :
    e = .app (.fvar "send") [te, me] := by
  unfold sendOperands? at h
  cases e with
  | app fn args =>
      cases fn with
      | fvar name =>
          cases args with
          | nil =>
              simp only [sendOperands?] at h
              cases h
          | cons t rest =>
              cases rest with
              | nil =>
                  simp only [sendOperands?] at h
                  cases h
              | cons u rest' =>
                  cases rest' with
                  | nil =>
                      -- args = [t, u]: the send head-pattern
                      simp only [sendOperands?] at h
                      split at h
                      · rename_i hcond
                        simp only [Option.some.injEq, Prod.mk.injEq] at h
                        obtain ⟨rfl, rfl⟩ := h
                        have hn : name = "send" := by simpa using hcond
                        rw [hn]
                      · cases h
                  | cons _ _ =>
                      simp only [sendOperands?] at h
                      cases h
      | _ =>
          simp only [sendOperands?] at h
          cases h
  | _ =>
      simp only [sendOperands?] at h
      cases h

/-- A send-dispatch success is a gated `trySend` on the consuming set:
the operands evaluated (the target as a natural integer literal), and
the append landed. -/
theorem sendDispatch_success (fuel : Nat) (ctx : Morph.Executable.Context)
    (system : ActorSystem) (i : Nat) (actor : Actor) (mailbox : List Expr)
    (te me : Expr) (system' : ActorSystem)
    (h : sendDispatch fuel ctx system i actor mailbox te me = some system') :
    ∃ t : Nat, ∃ m : Expr,
      Morph.Executable.evalWithFuel fuel ctx te =
        some (.lit (.int (.ofNat t))) ∧
      Morph.Executable.evalWithFuel fuel ctx me = some m ∧
      trySend { system with
          actors := system.actors.set i
            { actor with mailbox := mailbox } } t m = some system' := by
  unfold sendDispatch at h
  split at h
  · rename_i t hv1
    split at h
    · rename_i m hv2
      exact ⟨t, m, hv1, hv2, h⟩
    · contradiction
  · contradiction

/-- `send`'s append never touches an id: the id map is verbatim. -/
theorem send_ids (s : ActorSystem) (t : Nat) (m : Expr) :
    (send s t m).actors.map Actor.id = s.actors.map Actor.id := by
  unfold send
  induction s.actors with
  | nil => simp
  | cons a as ih =>
      simp only [List.map_cons]
      simp only [ih]
      split
      · simp
      · simp

/-- Two pool members with the same id are the same actor (the id map's
Nodup). -/
theorem eq_of_mem_of_id_eq {l : List Actor} (hnd : (l.map Actor.id).Nodup)
    {x y : Actor} (hx : x ∈ l) (hy : y ∈ l) (hid : x.id = y.id) : x = y := by
  induction l generalizing x y with
  | nil => cases hx
  | cons z zs ih =>
      simp only [List.mem_cons] at hx hy
      rcases hx with rfl | hx'
      · rcases hy with rfl | hy'
        · rfl
        · exfalso
          have hy' : Actor.id y ∈ zs.map Actor.id :=
            List.mem_map_of_mem hy'
          rw [← hid] at hy'
          exact (List.nodup_cons.mp hnd).1 hy'
      · rcases hy with rfl | hy'
        · exfalso
          have hx' : Actor.id x ∈ zs.map Actor.id :=
            List.mem_map_of_mem hx'
          rw [hid] at hx'
          exact (List.nodup_cons.mp hnd).1 hx'
        · exact ih (List.nodup_cons.mp hnd).2 hx' hy' hid

/-- A successful `trySend` never touches an id either. -/
theorem trySend_success_ids (S : ActorSystem) (t : Nat) (m : Expr)
    (s' : ActorSystem) (h : trySend S t m = some s') :
    S.actors.map Actor.id = s'.actors.map Actor.id := by
  unfold trySend at h
  split at h
  · contradiction
  · rename_i _ _
    split at h
    · rename_i _
      simp at h
      subst h
      exact (send_ids S t m).symm
    · contradiction

/-- **The capacity gate is boundedness-preserving** (ADR-035's
constructive side): a successful `trySend` lands a mailbox at most the
declared capacity — the gate's `length < cap` plus the one appended
message. -/
theorem trySend_success_bounded (S : ActorSystem) (t : Nat) (m : Expr)
    (hnd : (S.actors.map Actor.id).Nodup)
    (hb : MailboxBounded S) (s' : ActorSystem)
    (h : trySend S t m = some s') : MailboxBounded s' := by
  unfold trySend at h
  split at h
  · contradiction
  · rename_i target hfind
    -- the gate's beneficiary: the target is in the pool, id-matched
    have htmem : target ∈ S.actors := List.mem_of_find?_eq_some hfind
    have htid : target.id = t := by
      simpa using List.find?_some hfind
    split at h
    · rename_i hcap
      simp at h
      subst h
      intro a ha
      simp only [send, List.mem_map] at ha
      obtain ⟨x, hx, hax⟩ := ha
      split at hax
      · rename_i hcond
        subst hax
        -- the appended element is the target (the unique id-match):
        -- the gate bounds it
        have hxid : x.id = t := by simpa using hcond
        have hxt : x = target :=
          eq_of_mem_of_id_eq hnd hx htmem (hxid.trans htid.symm)
        subst hxt
        show (x.mailbox ++ [m]).length ≤ x.cap
        have hgate : x.mailbox.length < x.cap := by simpa using hcap
        have hlen : (x.mailbox ++ [m]).length = x.mailbox.length + 1 := by simp
        omega
      · subst hax
        -- untouched: verbatim from the input
        show x.mailbox.length ≤ x.cap
        exact hb x hx
    · contradiction

/-- Replacing one actor's mailbox record preserves the mailbox
boundedness when the new mailbox respects that actor's own capacity. -/
theorem setMailbox_bounded (system : ActorSystem) (i : Nat) (actor : Actor)
    (mailbox : List Expr)
    (hmb : mailbox.length ≤ actor.cap)
    (hb : MailboxBounded system) :
    MailboxBounded { system with
        actors := system.actors.set i { actor with mailbox := mailbox } } := by
  intro a ha
  rcases mem_set_eq_or_mem ha with rfl | ha'
  · exact hmb
  · exact hb a ha'

/-- A successful `trySend` changes mailboxes verbatim-or-append-only:
every actor of the sent system carries some input actor's id, and its
mailbox is that actor's mailbox or that mailbox with exactly the sent
message appended. -/
theorem trySend_success_mailboxes (S : ActorSystem) (t : Nat) (m : Expr)
    (s' : ActorSystem) (h : trySend S t m = some s') :
    ∀ a ∈ s'.actors,
      ∃ a₀ ∈ S.actors, a.id = a₀.id ∧
        (a.mailbox = a₀.mailbox ∨ a.mailbox = a₀.mailbox ++ [m]) := by
  unfold trySend at h
  split at h
  · contradiction
  · rename_i target _
    split at h
    · rename_i _
      simp at h
      subst h
      intro a ha
      simp only [send, List.mem_map] at ha
      obtain ⟨x, hx, hax⟩ := ha
      split at hax
      · subst hax
        exact ⟨x, hx, rfl, Or.inr rfl⟩
      · subst hax
        exact ⟨x, hx, rfl, Or.inl rfl⟩
    · contradiction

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

/-- Replacing one pool occupant with an id-equal actor preserves the
id map's Nodup (the set-form of `ids_map_set_eq`). -/
theorem setIds_nodup (system : ActorSystem) (i : Nat) (a : Actor)
    (hi : i < system.actors.length)
    (hid : a.id = (system.actors[i]'hi).id)
    (hnd : (system.actors.map Actor.id).Nodup) :
    (({ system with actors := system.actors.set i a }).actors.map Actor.id).Nodup := by
  rw [ids_map_set_eq system.actors a i hi hid]
  exact hnd

/-- **WFActors preservation** — the ADR-034 candidate pin, now landed:
a step (stuck or stepped) leaves the id map unduplicated. The step
replaces one actor's state expression; ids never change, so
`WFActors` carries over the scheduler's round-robin unchanged — the
hypothesis D4's round-robin argument chains on. -/
theorem stepActor_preserves_WFActors (system : ActorSystem) (fuel turn : Nat)
    (heap : Heap) (stack : Stack) (h : WFActors system) :
    WFActors (stepActor fuel system turn heap stack).2.1 := by
  unfold stepActor stepState WFActors
  cases hidx : system.actors[turn % system.actors.length]? with
  | none => exact h
  | some actor =>
      dsimp only
      obtain ⟨hi, hget⟩ := List.getElem?_eq_some_iff.mp hidx
      cases hmb : actor.mailbox with
      | nil =>
          simp only [hmb]
          cases hso : sendOperands? actor.state with
          | none =>
              dsimp only
              cases hval : Morph.Executable.evalWithFuel fuel
                  Morph.Executable.Context.empty actor.state with
              | some v =>
                  dsimp only
                  rw [ids_map_set_eq system.actors
                    { actor with state := v, mailbox := ([] : List Expr) }
                    (turn % system.actors.length) hi (by rw [hget])]
                  exact h
              | none => exact h
          | some p =>
              obtain ⟨te, me⟩ := p
              dsimp only
              cases hsd :
                  (sendDispatch fuel Morph.Executable.Context.empty system
                    (turn % system.actors.length) actor ([] : List Expr)
                    te me) with
              | some system' =>
                  simp only [hsd]
                  obtain ⟨t, m, hv1, hv2, hts⟩ :=
                    sendDispatch_success fuel Morph.Executable.Context.empty
                      system (turn % system.actors.length) actor
                      ([] : List Expr) te me system' hsd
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
              cases hval :
                  (Morph.Executable.evalWithFuel fuel
                    { Morph.Executable.Context.empty with
                      fvs := [("msg", msg)] } actor.state) with
              | some v =>
                  dsimp only
                  rw [ids_map_set_eq system.actors
                    { actor with state := v, mailbox := tail }
                    (turn % system.actors.length) hi (by rw [hget])]
                  exact h
              | none => exact h
          | some p =>
              obtain ⟨te, me⟩ := p
              dsimp only
              cases hsd :
                  (sendDispatch fuel
                    { Morph.Executable.Context.empty with
                      fvs := [("msg", msg)] }
                    system (turn % system.actors.length) actor tail te me)
                  with
              | some system' =>
                  simp only [hsd]
                  obtain ⟨t, m, hv1, hv2, hts⟩ :=
                    sendDispatch_success fuel
                      { Morph.Executable.Context.empty with
                        fvs := [("msg", msg)] }
                      system (turn % system.actors.length) actor tail te me
                      system' hsd
                  rw [← trySend_success_ids _ _ _ _ hts,
                    ids_map_set_eq system.actors
                      { actor with mailbox := tail }
                      (turn % system.actors.length) hi (by rw [hget])]
                  exact h
              | none => exact h

/-! ## Mailbox preservation (the D4-adjacent foundation) -/

/-- **Mailbox preservation** (the D4-adjacent foundation, ADR-035's
layer 0, restated for the delivery pump with the send-form): every
actor in a stepped system carries the id of some actor in the input
system, and its mailbox is one of: that actor's mailbox verbatim
(untouched); its tail (the delivery consumed the head); that mailbox
with exactly the sent message appended (the capacity-gated append); or
the consumed tail with exactly the sent message appended (the
self-send: consume, then the gate admitted). A step never reorders a
mailbox and appends at most one message, only through the gate. With
`WFActors` (distinct ids) this is the per-id scoping that replaces the
retired lookup strong form (ADR-036). The send/recv discipline
(ADR-035) extends this slice, it does not replace it. -/
theorem stepActor_preserves_mailboxes (system : ActorSystem) (fuel turn : Nat)
    (heap : Heap) (stack : Stack) :
    ∀ a ∈ (stepActor fuel system turn heap stack).2.1.actors,
      ∃ a₀ ∈ system.actors, a.id = a₀.id ∧
        (a.mailbox = a₀.mailbox ∨ a.mailbox = a₀.mailbox.drop 1 ∨
         ∃ m' : Expr, a.mailbox = a₀.mailbox ++ [m'] ∨
           a.mailbox = a₀.mailbox.drop 1 ++ [m']) := by
  unfold stepActor stepState
  cases hidx : system.actors[turn % system.actors.length]? with
  | none =>
      intro a ha
      exact ⟨a, ha, rfl, Or.inl rfl⟩
  | some actor =>
      dsimp only
      obtain ⟨hi, hget⟩ := List.getElem?_eq_some_iff.mp hidx
      have hmem : actor ∈ system.actors := by
        obtain ⟨_, hget⟩ := List.getElem?_eq_some_iff.mp hidx
        exact hget ▸ List.getElem_mem hi
      cases hmb : actor.mailbox with
      | nil =>
          simp only [hmb]
          cases hso : sendOperands? actor.state with
          | none =>
              dsimp only
              cases hval : Morph.Executable.evalWithFuel fuel
                  Morph.Executable.Context.empty actor.state with
              | some v =>
                  dsimp only
                  intro a ha
                  rcases mem_set_eq_or_mem ha with rfl | ha'
                  · exact ⟨actor, hmem, rfl, Or.inl (by simp [hmb])⟩
                  · exact ⟨a, ha', rfl, Or.inl rfl⟩
              | none =>
                  intro a ha
                  exact ⟨a, ha, rfl, Or.inl rfl⟩
          | some p =>
              obtain ⟨te, me⟩ := p
              dsimp only
              cases hsd :
                  (sendDispatch fuel Morph.Executable.Context.empty system
                    (turn % system.actors.length) actor ([] : List Expr)
                    te me) with
              | some system' =>
                  simp only [hsd]
                  obtain ⟨t, m, hv1, hv2, hts⟩ :=
                    sendDispatch_success fuel Morph.Executable.Context.empty
                      system (turn % system.actors.length) actor
                      ([] : List Expr) te me system' hsd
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
                  intro a ha
                  exact ⟨a, ha, rfl, Or.inl rfl⟩
      | cons msg tail =>
          dsimp only
          cases hso : sendOperands? actor.state with
          | none =>
              dsimp only
              cases hval :
                  (Morph.Executable.evalWithFuel fuel
                    { Morph.Executable.Context.empty with
                      fvs := [("msg", msg)] } actor.state) with
              | some v =>
                  dsimp only
                  intro a ha
                  rcases mem_set_eq_or_mem ha with rfl | ha'
                  · -- the delivered actor: the mailbox is the tail
                    refine ⟨actor, hmem, rfl, Or.inr (Or.inl ?_)⟩
                    simp [hmb]
                  · exact ⟨a, ha', rfl, Or.inl rfl⟩
              | none =>
                  intro a ha
                  exact ⟨a, ha, rfl, Or.inl rfl⟩
          | some p =>
              obtain ⟨te, me⟩ := p
              dsimp only
              cases hsd :
                  (sendDispatch fuel
                    { Morph.Executable.Context.empty with
                      fvs := [("msg", msg)] }
                    system (turn % system.actors.length) actor tail te me)
                  with
              | some system' =>
                  simp only [hsd]
                  obtain ⟨t, m, hv1, hv2, hts⟩ :=
                    sendDispatch_success fuel
                      { Morph.Executable.Context.empty with
                        fvs := [("msg", msg)] }
                      system (turn % system.actors.length) actor tail te me
                      system' hsd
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
                  -- the delivery withdrawn wholesale: verbatim
                  intro a ha
                  exact ⟨a, ha, rfl, Or.inl rfl⟩

/-- **`MailboxBounded` preservation** (ADR-035): a step preserves the
mailbox-boundedness invariant. The kept mailbox is the actor's own or
its tail (a shrink), so the consuming set is bounded; the send's append
goes through the capacity gate (`trySend_success_bounded` — the gate
exercised); the refusals return the input verbatim. The twin of
`WFActors` preservation. The send's premise is `WFActors`: the gate
checks the FIRST id-match, so id-uniqueness is what makes the gate bind
every updated actor. -/
theorem stepActor_preserves_bounded (system : ActorSystem) (fuel turn : Nat)
    (heap : Heap) (stack : Stack) (h : MailboxBounded system)
    (hnd : WFActors system) :
    MailboxBounded (stepActor fuel system turn heap stack).2.1 := by
  unfold stepActor stepState MailboxBounded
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
          simp only [hmb]
          cases hso : sendOperands? actor.state with
          | none =>
              dsimp only
              cases hval : Morph.Executable.evalWithFuel fuel
                  Morph.Executable.Context.empty actor.state with
              | some v =>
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
              cases hsd :
                  (sendDispatch fuel Morph.Executable.Context.empty system
                    (turn % system.actors.length) actor ([] : List Expr)
                    te me) with
              | some system' =>
                  simp only [hsd]
                  -- the kept mailbox is []: the set is bounded trivially,
                  -- and its id map is the input's (uniqueness carries over)
                  have hset := setMailbox_bounded system
                    (turn % system.actors.length) actor ([] : List Expr)
                    (by simp) h
                  have hsetnd := setIds_nodup system
                    (turn % system.actors.length)
                    { actor with mailbox := ([] : List Expr) } hi
                    (by rw [hget]) hnd
                  obtain ⟨t, m, hv1, hv2, hts⟩ :=
                    sendDispatch_success fuel Morph.Executable.Context.empty
                      system (turn % system.actors.length) actor
                      ([] : List Expr) te me system' hsd
                  exact trySend_success_bounded _ _ _ hsetnd hset _ hts
              | none =>
                  intro a ha
                  exact h a ha
      | cons msg tail =>
          dsimp only
          cases hso : sendOperands? actor.state with
          | none =>
              dsimp only
              cases hval :
                  (Morph.Executable.evalWithFuel fuel
                    { Morph.Executable.Context.empty with
                      fvs := [("msg", msg)] } actor.state) with
              | some v =>
                  dsimp only
                  intro a ha
                  rcases mem_set_eq_or_mem ha with rfl | ha'
                  · -- the updated actor: mailbox = tail, a shrink
                    have h1 : actor.mailbox.length ≤ actor.cap := h actor hmem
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
              cases hsd :
                  (sendDispatch fuel
                    { Morph.Executable.Context.empty with
                      fvs := [("msg", msg)] }
                    system (turn % system.actors.length) actor tail te me)
                  with
              | some system' =>
                  simp only [hsd]
                  -- the kept mailbox is the tail: a shrink of the old; the
                  -- set's id map is the input's (uniqueness carries over)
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
                  obtain ⟨t, m, hv1, hv2, hts⟩ :=
                    sendDispatch_success fuel
                      { Morph.Executable.Context.empty with
                        fvs := [("msg", msg)] }
                      system (turn % system.actors.length) actor tail te me
                      system' hsd
                  exact trySend_success_bounded _ _ _ hsetnd hset _ hts
              | none =>
                  -- refused: the delivery withdrawn wholesale — verbatim
                  intro a ha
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

/-- A fragment member is never a send-request: the send-free fragment's
steps never dispatch (the strengthened progress's scoping rests on
this). -/
theorem actorStmts_sendOperands?_none (e : Expr) (h : ActorStmts e) :
    sendOperands? e = none := by
  induction h with
  | litV _ => rfl
  | lamV _ _ => rfl
  | noneV => rfl
  | blockV _ _ _ => rfl
  | fvarMsg => rfl

/-! ## Progress -/

/-- **A stuck step is witnessed** (D3 statement, S16 exit shape). Stronger
than the §4 sketch: no `WFActors` hypothesis is needed — a stuck step names
the scheduled actor, its evaluation context, and its refusal — a failing
evaluation or a refused send — whether or not the system is well-formed. -/
theorem actors_progress (system : ActorSystem) (fuel turn : Nat)
    (heap : Heap) (stack : Stack) :
    stepActor fuel system turn heap stack = (.stuck, system, heap, stack) →
    Nonempty (DeadlockWitness system fuel turn) := by
  unfold stepActor stepState
  cases hidx : system.actors[turn % system.actors.length]? with
  | none => intro heq; simp at heq
  | some actor =>
      dsimp only
      cases hmb : actor.mailbox with
      | nil =>
          simp only [hmb]
          cases hso : sendOperands? actor.state with
          | none =>
              dsimp only
              cases hval : Morph.Executable.evalWithFuel fuel
                  Morph.Executable.Context.empty actor.state with
              | some v => intro heq; simp at heq
              | none =>
                  intro heq
                  exact ⟨.unevaluable actor (turn % system.actors.length)
                    hidx rfl Morph.Executable.Context.empty hval⟩
          | some p =>
              obtain ⟨te, me⟩ := p
              dsimp only
              cases hsd :
                  (sendDispatch fuel Morph.Executable.Context.empty system
                    (turn % system.actors.length) actor ([] : List Expr)
                    te me) with
              | some system' => intro heq; simp at heq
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
              cases hval :
                  (Morph.Executable.evalWithFuel fuel
                    { Morph.Executable.Context.empty with
                      fvs := [("msg", msg)] } actor.state) with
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
              cases hsd :
                  (sendDispatch fuel
                    { Morph.Executable.Context.empty with
                      fvs := [("msg", msg)] }
                    system (turn % system.actors.length) actor tail te me)
                  with
              | some system' => intro heq; simp at heq
              | none =>
                  intro heq
                  exact ⟨.refusedSend actor (turn % system.actors.length)
                    tail hidx rfl
                    { Morph.Executable.Context.empty with
                      fvs := [("msg", msg)] }
                    ⟨te, me, sendOperands?_some_form hso, hsd⟩⟩

/-- **Stuck steps contain themselves**: when a step is stuck, the returned
system is the input system — a refused evaluation or a refused send left
every other actor's state, every mailbox, and `nextId` untouched. This is
the D3 containment fact under the delivery pump with the send-form
dispatch (ADR-036): the delivery is withdrawn wholesale on failure (the
message re-pends — the robust retry) and the send-dispatch's refusal
returns the input verbatim, so every stuck branch returns the input
system verbatim. -/
theorem stepActor_stuck_system_unchanged (system : ActorSystem) (fuel turn : Nat)
    (heap : Heap) (stack : Stack)
    (h : (stepActor fuel system turn heap stack).1 = .stuck) :
    (stepActor fuel system turn heap stack).2.1 = system := by
  unfold stepActor stepState at h ⊢
  cases hidx : system.actors[turn % system.actors.length]? with
  | none => simp only [hidx] at h; simp at h
  | some actor =>
      simp only [hidx] at h; dsimp only
      cases hmb : actor.mailbox with
      | nil =>
          simp only [hmb] at h; dsimp only
          cases hsop : sendOperands? actor.state with
          | none =>
              simp only [hsop] at h; dsimp only
              cases hval : Morph.Executable.evalWithFuel fuel
                  Morph.Executable.Context.empty actor.state with
              | none => rfl
              | some v => simp only [hval] at h; simp at h
          | some p =>
              obtain ⟨te, me⟩ := p
              simp only [hsop] at h; dsimp only
              cases hsd :
                  (sendDispatch fuel Morph.Executable.Context.empty system
                    (turn % system.actors.length) actor ([] : List Expr)
                    te me) with
              | none => rfl
              | some system' => simp only [hsd] at h; simp at h
      | cons msg tail =>
          simp only [hmb] at h; dsimp only
          cases hsop : sendOperands? actor.state with
          | none =>
              simp only [hsop] at h; dsimp only
              cases hval :
                  (Morph.Executable.evalWithFuel fuel
                    { Morph.Executable.Context.empty with
                      fvs := [("msg", msg)] } actor.state) with
              | none => rfl
              | some v => simp only [hval] at h; simp at h
          | some p =>
              obtain ⟨te, me⟩ := p
              simp only [hsop] at h; dsimp only
              cases hsd :
                  (sendDispatch fuel
                    { Morph.Executable.Context.empty with
                      fvs := [("msg", msg)] }
                    system (turn % system.actors.length) actor tail te me)
                  with
              | none => rfl
              | some system' => simp only [hsd] at h; simp at h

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
  unfold stepActor stepState
  split
  · rfl
  · rename_i actor heq
    have hmem : actor ∈ system.actors := by
      obtain ⟨hi, hget⟩ := List.getElem?_eq_some_iff.mp heq
      exact hget ▸ List.getElem_mem hi
    -- a fragment member is never a send-request: the dispatch never fires
    have hno : sendOperands? actor.state = none :=
      actorStmts_sendOperands?_none _ (hall actor hmem)
    split
    · -- autonomy: the empty context; the state's scoping is the
      -- hypothesis's (it must not lean on a delivery — none happens)
      simp only [hno]
      obtain ⟨v, hv⟩ := actorStmts_eval_some actor.state (hall actor hmem)
        Context.empty (hmsg actor hmem) fuel (hcost actor hmem)
      simp [hv]
    · rename_i msg tail _
      -- delivery: the pump has bound the head as "msg" — the delivered
      -- context scopes every state verbatim
      simp only [hno]
      have hdel : DeliveredCtx
          { Morph.Executable.Context.empty with fvs := [("msg", msg)] } :=
        ⟨msg, by simp [Context.getFv?]⟩
      obtain ⟨v, hv⟩ := actorStmts_eval_some actor.state (hall actor hmem)
        { Morph.Executable.Context.empty with fvs := [("msg", msg)] }
        (FragmentIn.delivered _ hdel) fuel (hcost actor hmem)
      simp [hv]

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
  ⟨.unevaluable aFvar 0 rfl rfl Context.empty rfl⟩

/-- Fuel exhaustion is `stuck`, witnessed the same way. -/
example : Nonempty (DeadlockWitness sysFvar 0 0) :=
  ⟨.unevaluable aFvar 0 rfl rfl Context.empty rfl⟩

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
  ⟨.unevaluable aStuckMsg 0 rfl rfl
    { Context.empty with fvs := [("msg", .lit (.int 7))] } rfl⟩

/-! ## D4: the deadlock bridge (the ActorDeadlock spec ↔ the runtime) -/

/-- The capacity gate as the runtime's channel refusal (ADR-035's
contract, the D4 bridge's send side): a send is refused exactly when the
target is missing from the pool or is at capacity. -/
theorem trySend_none_iff (S : ActorSystem) (t : Nat) (m : Expr) :
    trySend S t m = none ↔
    (S.actors.find? (fun a => a.id == t)).isSome = false ∨
    ∃ target, S.actors.find? (fun a => a.id == t) = some target ∧
      ¬ (target.mailbox.length < target.cap) := by
  unfold trySend
  cases hf : S.actors.find? (fun a => a.id == t) with
  | none =>
      simp [hf]
  | some target =>
      simp only [hf, Option.isSome_some]
      by_cases hc : target.mailbox.length < target.cap
      · simp [hf, hc]
      · simp only [hf, hc]
        exact ⟨fun _ => Or.inr ⟨target, rfl, hc⟩, fun _ => rfl⟩

/-- A system-level stuck state (D4): EVERY pool position's step is
stuck — the runtime's deadlock. Over the round-robin this is the
evaluator-producible counterexample the roadmap asks for (mirroring the
C8 refusal pins). -/
def SystemDeadlocked (fuel : Nat) (system : ActorSystem) (heap : Heap)
    (stack : Stack) : Prop :=
  ∀ turn : Nat, (stepActor fuel system turn heap stack).1 = .stuck

/-- **The D3/D4 bridge**: a deadlocked system is witnessed at every
position — each stuck step names its scheduled actor, its evaluation
context, and its refusal (a failing evaluation or a refused send). The
spec-level progress invariant's runtime counterpart: the runtime never
gets stuck WITHOUT a witness. -/
theorem systemDeadlocked_witnessed (fuel : Nat) (system : ActorSystem)
    (heap : Heap) (stack : Stack)
    (h : SystemDeadlocked fuel system heap stack) (turn : Nat) :
    Nonempty (DeadlockWitness system fuel turn) := by
  exact actors_progress system fuel turn heap stack
    (stepActor_stuck_eq system fuel turn heap stack (h turn))

/-! ## Send-form pins (ADR-036) -/

/-- A send-request steps and appends to the target's mailbox: the
capacity gate admits, the message lands. -/
private def aSender : Actor :=
  { id := 0, state := .app (.fvar "send") [.lit (.int 1), .lit (.int 42)],
    mailbox := [], cap := 4 }

private def aReceiver : Actor :=
  { id := 1, state := .lit (.int 0), mailbox := [], cap := 4 }

private def sysSend : ActorSystem := { actors := [aSender, aReceiver], nextId := 2 }

example : (stepActor 256 sysSend 0 [] []).1 = .stepped := rfl

example : (stepActor 256 sysSend 0 [] []).2.1.actors[1]?.map Actor.mailbox =
    some [.lit (.int 42)] := rfl

/-- The refused send: the target is at capacity — the step is stuck and
the system returns verbatim (the message lost, the model's contract),
witnessed by the send-dispatch refusal. -/
private def sysSendFull : ActorSystem :=
  { actors := [aSender,
      { id := 1, state := .lit (.int 0), mailbox := [.lit (.int 9)], cap := 1 }],
    nextId := 2 }

example : stepActor 256 sysSendFull 0 [] [] =
    (.stuck, sysSendFull, [], []) := rfl

example : Nonempty (DeadlockWitness sysSendFull 256 0) :=
  ⟨.refusedSend aSender 0 [] rfl rfl Morph.Executable.Context.empty
    ⟨.lit (.int 1), .lit (.int 42), rfl, rfl⟩⟩

/-- A send to a missing target refuses the same way. -/
private def sysSendMissing : ActorSystem :=
  { actors := [aSender, aReceiver], nextId := 2 }

example : stepActor 256
    { sysSendMissing with actors := [aSender] } 0 [] [] =
    (.stuck, { sysSendMissing with actors := [aSender] }, [], []) := rfl

/-- **The mutual-capacity deadlock** (D4's executable counterexample):
two senders, each at the other's capacity — every step refuses, the
system never progresses, the re-pend keeps the state verbatim forever. -/
private def deadA : Actor :=
  { id := 0, state := .app (.fvar "send") [.lit (.int 1), .lit (.int 1)],
    mailbox := [.lit (.int 9)], cap := 1 }

private def deadB : Actor :=
  { id := 1, state := .app (.fvar "send") [.lit (.int 0), .lit (.int 2)],
    mailbox := [.lit (.int 9)], cap := 1 }

private def sysDeadlock : ActorSystem := { actors := [deadA, deadB], nextId := 2 }

example : SystemDeadlocked 256 sysDeadlock [] [] := by
  intro turn
  unfold stepActor stepState
  have hl : sysDeadlock.actors.length = 2 := rfl
  have h2 : turn % sysDeadlock.actors.length = turn % 2 := by rw [hl]
  rcases Nat.mod_two_eq_zero_or_one turn with hm | hm
  · rw [h2, hm]; rfl
  · rw [h2, hm]; rfl

example : Nonempty (DeadlockWitness sysDeadlock 256 0) :=
  ⟨.refusedSend deadA 0 (deadA.mailbox) rfl rfl
    Morph.Executable.Context.empty
    ⟨.lit (.int 1), .lit (.int 1), rfl, rfl⟩⟩

example : Nonempty (DeadlockWitness sysDeadlock 256 1) :=
  ⟨.refusedSend deadB 1 (deadB.mailbox) rfl rfl
    Morph.Executable.Context.empty
    ⟨.lit (.int 0), .lit (.int 2), rfl, rfl⟩⟩

end Morph.ActorProgress
