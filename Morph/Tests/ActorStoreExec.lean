/- Copyright 2024-2025 The Morph Project Authors
SPDX-License-Identifier: Apache-2.0
-/

import Morph.ActorStore
import Morph.Proofs.Memory.Safety

namespace Tests.ActorStoreExec

open Morph Morph.Runtime Morph.ActorStore Morph.StoreEval Morph.Executable
  Morph.Syntax Morph.Core

/- The list-index notation needs an inhabitant. -/
deriving instance Inhabited for Morph.Runtime.Actor

/-!
# The actor step over the store, pinned end to end (R2)

The integration test for ADR-037's integration: the delivery pump
(`stepActorStore`) runs actor states through `evalStore` over the
authority, the store threads through every arm, and the bridge keeps the
pure step's scope for store-free states.

The whole-store record has no `BEq` (the bytes are an `Array`), so the
pins name the value part, the observable readbacks (the cursor, the
block table's membership), and the mailbox states — what the differential
compares anyway.
-/

/-- A ref-creating actor's autonomy step mints the block *through the
system step*: the outcome is stepped, the actor's new state carries the
minted location, and the store's cursor advanced. -/
example : ((Id.run do
    let (sys0, _) := spawn emptyActorSystem
      (.refCreate (.lit (.int 1)) .iso .intType) 4
    let (out, sys1, store1) := stepActorStore 8 sys0 0 Memory.empty
    pure (out, sys1.actors[0]!.state, store1.nextBlockId))
    == (ActorStepOutcome.stepped, Expr.lit (Core.Value.loc 0), 1)) = true := by
  native_decide

/-- The minted authority is live in the stepped store. -/
example : ((Id.run do
    let (sys0, _) := spawn emptyActorSystem
      (.refCreate (.lit (.int 1)) .iso .intType) 4
    let (_, _, store1) := stepActorStore 8 sys0 0 Memory.empty
    pure (store1.getBlock? ⟨0⟩).isSome) == true) = true := by
  native_decide

/-- A store-touching step keeps the store safe (the theorem's executable
witness: `HeapSafe` is decidable). -/
example : ((Id.run do
    let (sys0, _) := spawn emptyActorSystem
      (.refCreate (.lit (.int 1)) .iso .intType) 4
    let (_, _, store1) := stepActorStore 8 sys0 0 Memory.empty
    pure (decide (Memory.HeapSafe store1))) == true) = true := by
  native_decide

/-- The store-free bridge: a pure state's step leaves the store
untouched (no blocks minted, the cursor unchanged) — the executable
witness of `stepActorStore_eq_pure`. -/
example : ((Id.run do
    let (sys0, _) := spawn emptyActorSystem
      (.binop .add (.lit (.int 1)) (.lit (.int 1))) 4
    let (out, sys1, store1) := stepActorStore 8 sys0 0 Memory.empty
    pure (out, sys1.actors[0]!.state, store1.nextBlockId,
      store1.blocks.isEmpty))
    == (ActorStepOutcome.stepped, Expr.lit (Core.Value.int 2), 0, true)) = true := by
  native_decide

/-- The send dispatch over the store: a store-aware message (a fresh
block) crosses actor boundaries — actor 1 sends a minted reference to
actor 0; the block lands in the store, and actor 0's mailbox carries the
location. -/
example : ((Id.run do
    let (sys0, _) := spawn emptyActorSystem (.lit (.int 0)) 4
    let (sys1, _) := spawn sys0
      (.app (.fvar "send")
        [(.lit (.int 0)), (.refCreate (.lit (.int 1)) .iso .intType)]) 4
    let (out, sys2, store1) := stepActorStore 8 sys1 1 Memory.empty
    pure (out, sys2.actors[0]!.mailbox, sys2.actors[1]!.mailbox,
      store1.nextBlockId))
    == (ActorStepOutcome.stepped, [Expr.lit (Core.Value.loc 0)], [], 1)) = true := by
  native_decide

/-- Delivery binds the mailbox head as `"msg"`: an actor whose state is
the message evaluates it store-aware, and the consumed mailbox is the
tail. -/
example : ((Id.run do
    let (sys0, _) := spawn emptyActorSystem (.lit (.int 0)) 4
    let (sys1, _) := spawn sys0 (.fvar "msg") 4
    let sys2 := send sys1 1 (.lit (.loc 0))
    let (out, sys3, store1) := stepActorStore 8 sys2 1 Memory.empty
    pure (out, sys3.actors[1]!.state, sys3.actors[1]!.mailbox,
      store1.nextBlockId))
    == (ActorStepOutcome.stepped, Expr.lit (Core.Value.loc 0), [], 0)) = true := by
  native_decide

/-- A send to a missing target refuses: stuck, and the store is
untouched (no blocks minted). -/
example : ((Id.run do
    let (sys0, _) := spawn emptyActorSystem
      (.app (.fvar "send")
        [(.lit (.int 9)), (.refCreate (.lit (.int 1)) .iso .intType)]) 4
    let (out, sys1, store1) := stepActorStore 8 sys0 0 Memory.empty
    pure (out, store1.nextBlockId, store1.blocks.isEmpty))
    == (ActorStepOutcome.stuck, 0, true)) = true := by
  native_decide

end Tests.ActorStoreExec
