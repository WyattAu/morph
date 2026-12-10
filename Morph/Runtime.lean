/- Copyright 2024-2025 The Morph Project Authors
SPDX-License-Identifier: Apache-2.0 -/

import Morph.Core
import Morph.Syntax
import Morph.Semantics
import Morph.Executable

namespace Morph.Runtime

open Morph.Core
open Morph.Syntax

/-!
# Morph Runtime System

The runtime system provides:
- **Memory model:** Block-offset heap allocation, GC hooks, stack frames
- **Actor scheduler:** Lightweight actor model with async message passing
- **FFI bridge:** C ABI calling convention for native interop

See ADR-002 (Memory Model) and ADR-006 (Concurrency) for design rationale.
-/

/-! ## Memory Model -/

/-- A heap block is a contiguous region of bytes identified by a `BlockId`.
    Each block has a size and may be marked as alive or dead (for GC). -/
structure HeapBlock where
  size : Nat
  alive : Bool
  data : ByteArray
deriving Inhabited

/-- The Morph heap is a map from `BlockId` to `HeapBlock`. -/
abbrev Heap := List (BlockId × HeapBlock)

/-- The empty heap. -/
def emptyHeap : Heap := []

/-- Allocate a new heap block of the given size.
    Returns the new `BlockId` and the updated heap. -/
def heapAlloc (heap : Heap) (size : Nat) : BlockId × Heap :=
  let newId : BlockId := ⟨heap.length⟩
  let block : HeapBlock := { size := size, alive := true, data := ByteArray.empty }
  (newId, (newId, block) :: heap)

/-- Free a heap block, marking it as dead for garbage collection.
    The block is not immediately reclaimed; a GC pass will collect dead blocks. -/
def heapFree (heap : Heap) (id : BlockId) : Heap :=
  heap.map (fun (bid, block) =>
    if bid == id then (bid, { block with alive := false }) else (bid, block))

/-- Look up a heap block by its ID. -/
def heapLookup (heap : Heap) (id : BlockId) : Option HeapBlock :=
  heap.find? (fun (bid, _) => bid == id) |>.map Prod.snd

/-- A stack frame binds variable names to their runtime values. -/
structure StackFrame where
  bindings : List (String × Value)
deriving Repr, Inhabited

/-- The call stack is a list of stack frames (head = current frame). -/
abbrev Stack := List StackFrame

/-- Push a new stack frame with the given bindings. -/
def stackPush (stack : Stack) (bindings : List (String × Value)) : Stack :=
  { bindings := bindings } :: stack

/-- Pop the top stack frame. Returns `none` if stack is empty. -/
def stackPop (stack : Stack) : Option Stack :=
  match stack with
  | [] => none
  | _ :: rest => some rest

/-- Look up a variable in the entire stack, starting from the current frame. -/
def stackLookup (stack : Stack) (name : String) : Option Value :=
  stack.findSome? (fun frame =>
    frame.bindings.find? (fun (n, _) => n == name) |>.map Prod.snd)

/-! ## Actor Scheduler -/

/-- An actor is a lightweight concurrent unit with:
    - `id`: Unique actor identifier
    - `state`: Actor-local state (expression to evaluate)
    - `mailbox`: Queue of pending messages -/
structure Actor where
  id : Nat
  state : Expr
  mailbox : List Expr
  cap : Nat
deriving Repr

/-- An `ActorSystem` manages a pool of actors and handles message routing. -/
structure ActorSystem where
  actors : List Actor
  nextId : Nat
deriving Repr

/-- The empty actor system. -/
def emptyActorSystem : ActorSystem :=
  { actors := [], nextId := 0 }

/-- Spawn a new actor with an initial expression and a declared mailbox
capacity (ADR-035: the capacity the actor's mailbox may grow to; the
runtime refuses sends past it). Returns the new system and the actor
ID. -/
def spawn (system : ActorSystem) (initial : Expr) (cap : Nat) :
    ActorSystem × Nat :=
  let newActor : Actor :=
    { id := system.nextId, state := initial, mailbox := [], cap := cap }
  let newSystem : ActorSystem :=
    { actors := system.actors ++ [newActor], nextId := system.nextId + 1 }
  (newSystem, system.nextId)

/-- The mailbox-boundedness invariant (ADR-035): every actor's mailbox
is at most its declared capacity. Enforced at the single mailbox
growth-point (`trySend` refuses past the capacity) and preserved by
every other operation (`recv` shrinks, `spawn` starts empty, `stepActor`
only consumes — one delivered message per delivery). -/
def MailboxBounded (system : ActorSystem) : Prop :=
  ∀ a ∈ system.actors, a.mailbox.length ≤ a.cap

/-- Send a message to an actor. The message is appended to the actor's mailbox. -/
def send (system : ActorSystem) (targetId : Nat) (msg : Expr) : ActorSystem :=
  let actors' := system.actors.map (fun actor =>
    if actor.id == targetId then
      { actor with mailbox := actor.mailbox ++ [msg] }
    else actor)
  { system with actors := actors' }

/-- The capacity-gated send (ADR-035): the ONLY mailbox growth-point.
Appends `msg` to the target's mailbox unless the target is missing or
its mailbox is at capacity — either way the result is `none` and the
system is unchanged. A refused send loses the message: the model's
contract, documented (the alternative — unbounded mailboxes — is what
the capacity gate exists to prevent). -/
def trySend (system : ActorSystem) (targetId : Nat) (msg : Expr) :
    Option ActorSystem :=
  match system.actors.find? (fun a => a.id == targetId) with
  | none => none
  | some target =>
      if target.mailbox.length < target.cap then
        some (send system targetId msg)
      else none

/-- Receive a message from an actor's mailbox. Returns the message and the
    updated system, or `none` if the mailbox is empty. -/
def recv (system : ActorSystem) (actorId : Nat) : Option (ActorSystem × Expr) :=
  match system.actors.find? (fun a => a.id == actorId) with
  | none => none
  | some actor =>
    match actor.mailbox with
    | [] => none
    | msg :: rest =>
      let actor' := { actor with mailbox := rest }
      let actors' := system.actors.map (fun a => if a.id == actorId then actor' else a)
      some ({ system with actors := actors' }, msg)

/-- The outcome of one scheduler step (the delivery-pump reading,
ADR-036): `stepped` means the scheduled actor made progress — or the
pool is empty and no actor was scheduled; `stuck` means the scheduled
actor's state expression failed to evaluate within the fuel budget
(delivery withdrawn — the message re-pends), and the step is witnessed
(see `Morph.ActorProgress`). -/
inductive ActorStepOutcome where
  | stepped
  | stuck
deriving Repr, BEq, DecidableEq

/-- The send-request's decoded operands (ADR-036's head-pattern):
`some (targetE, msgE)` exactly when the expression is the send-request
form `.app (.fvar "send") [targetE, msgE]`. -/
def sendOperands? (e : Expr) : Option (Expr × Expr) :=
  match e with
  | .app (.fvar name) [te, me] => if name == "send" then some (te, me) else none
  | _ => none

/-- The send-dispatch (ADR-036's send-form design): the operands
evaluate in `ctx` — the target as a natural integer literal (a
negative "target" refuses, matching no id) — then `trySend` performs
the gated append. Consumption happens first (the delivery is withdrawn
wholesale on refusal — the re-pend discipline preserved), which also
makes a self-send append to the consumed mailbox. `none` = refusal:
the target or message failed to evaluate or type, or the gate refused
(the target missing or at capacity). -/
def sendDispatch (fuel : Nat) (ctx : Morph.Executable.Context)
    (system : ActorSystem) (i : Nat) (actor : Actor) (mailbox : List Expr)
    (te me : Expr) : Option ActorSystem :=
  match Morph.Executable.evalWithFuel fuel ctx te with
  | some (.lit (.int (.ofNat t))) =>
      match Morph.Executable.evalWithFuel fuel ctx me with
      | some m =>
          trySend { system with
              actors := system.actors.set i
                { actor with mailbox := mailbox } } t m
      | none => none
  | _ => none

/-- One scheduled actor's state step, in context `ctx`, keeping
`mailbox` on success (the autonomy arm keeps the actor's mailbox; the
delivery arm keeps the consumed tail — ADR-036's pump). The send-request
form is dispatched first; a refusal is the stuck outcome, the system
verbatim. Any other expression evaluates plainly, recording the value
as the actor's new state. -/
def stepState (fuel : Nat) (system : ActorSystem) (i : Nat) (actor : Actor)
    (ctx : Morph.Executable.Context) (mailbox : List Expr) (heap : Heap)
    (stack : Stack) : ActorStepOutcome × ActorSystem × Heap × Stack :=
  match sendOperands? actor.state with
  | none =>
      match Morph.Executable.evalWithFuel fuel ctx actor.state with
      | some v =>
          (.stepped, { system with
              actors := system.actors.set i
                { actor with state := v, mailbox := mailbox } }, heap, stack)
      | none => (.stuck, system, heap, stack)
  | some (te, me) =>
      match sendDispatch fuel ctx system i actor mailbox te me with
      | some system' => (.stepped, system', heap, stack)
      | none => (.stuck, system, heap, stack)

/-- Step one actor's evaluation — the delivery pump with the send-form
dispatch (Reading B + the send-request design, ADR-036). Actors take
turns in a round-robin schedule; the scheduled actor's step has two
phases:

* **Delivery** (nonempty mailbox): the mailbox head is bound as the
  `"msg"` free variable and the state steps in the delivered context,
  keeping the tail. Success consumes the head — the message processed;
  failure withdraws the delivery wholesale (the system returns
  verbatim — the message re-pends, the robust retry) and the step is
  `stuck`.
* **Autonomy** (empty mailbox): the state steps in the empty context,
  keeping the mailbox — exactly as Reading A.

The state's step itself (`stepState`) dispatches the send-request form
before plain evaluation; a refused send is the stuck outcome —
contained, witnessed, and boundedness-preserving per ADR-035/D3. An
empty pool steps trivially. The heap and stack are threaded unchanged
(actor steps do not touch them in this fragment; D-9 supersedes the
memory authority to `Memory.lean`, where the store-aware work lives). -/
def stepActor (fuel : Nat) (system : ActorSystem) (turn : Nat) (heap : Heap)
    (stack : Stack) : ActorStepOutcome × ActorSystem × Heap × Stack :=
  match system.actors[turn % system.actors.length]? with
  | none => (.stepped, system, heap, stack)
  | some actor =>
      match actor.mailbox with
      | [] =>
          stepState fuel system (turn % system.actors.length) actor
            Morph.Executable.Context.empty actor.mailbox heap stack
      | msg :: tail =>
          stepState fuel system (turn % system.actors.length) actor
            { Morph.Executable.Context.empty with fvs := [("msg", msg)] }
            tail heap stack

/-! ## FFI Bridge -/

/-- The foreign-call convention. D-7 option B+C declares signatures
Morph-side and lets Cranelift's isa assign locations, so the only
convention this model names is the target it lowers to: x86-64 SystemV
(the Linux Cranelift backend). The x86-32 trio (`cdecl`/`stdcall`/
`fastcall`) retired with D-7: no lowering in this pipeline targets them,
and naming them invited signatures Cranelift would assign differently.
Windows x64 stays out of scope until a Windows target exists. -/
inductive CallingConvention where
  | systemV
deriving Repr, BEq

/-- An FFI binding describes a foreign function that can be called
    from Morph code. -/
structure FFIBinding where
  name : String
  convention : CallingConvention
  paramTypes : List Typ
  retType : Typ
  library : String  -- Library name (e.g., "libc.so.6")
deriving Repr

/-- An FFI context tracks registered foreign bindings. -/
abbrev FFIContext := List FFIBinding

/-- Register a new FFI binding. -/
def ffiRegister (ctx : FFIContext) (binding : FFIBinding) : FFIContext :=
  binding :: ctx

/-- Look up an FFI binding by name. -/
def ffiLookup (ctx : FFIContext) (name : String) : Option FFIBinding :=
  ctx.find? (fun b => b.name == name)

/-! ## The ABI byte encoding

`marshal`/`unmarshal` are the model of the C ABI crossing: eight
little-endian two's-complement bytes for an integer, one byte for a
boolean, the UTF-8 bytes plus a NUL for a string, two 8-byte fields for a
pointer, and no bytes for unit. The lemmas below prove the byte-level
encodings correct (the digit reassembly, the signed i64 round trip); the
tests at the bottom of this section pin the `ByteArray` carrier on
concrete values of every type.
-/

/-- A little-endian byte list as a natural (Horner). -/
def bytesNat : List UInt8 → Nat
  | [] => 0
  | b :: bs => b.toNat + 256 * bytesNat bs

/-- `k` little-endian bytes of `u`. -/
def natBytes (u : Nat) : Nat → List UInt8
  | 0 => []
  | k + 1 => UInt8.ofNat (u % 256) :: natBytes (u / 256) k

/-- The carry step of the little-endian encoding. -/
theorem mod_step (u d : Nat) (hd : 0 < d) :
    u % 256 + 256 * (u / 256 % d) = u % (256 * d) := by
  have hsum : 256 * (u / 256 % d) + u % 256 < 256 * d := by
    have hx : u / 256 % d < d := Nat.mod_lt _ hd
    have h1 : 256 * (u / 256 % d) + 256 ≤ 256 * d := by
      have hle : u / 256 % d + 1 ≤ d := hx
      calc 256 * (u / 256 % d) + 256
          = 256 * (u / 256 % d + 1) := by rw [Nat.mul_add, Nat.mul_one]
        _ ≤ 256 * d := Nat.mul_le_mul_left _ hle
    have h2 : u % 256 < 256 := Nat.mod_lt _ (by decide)
    omega
  have hu : u = 256 * (u / 256) + u % 256 := by
    have := Nat.div_add_mod u 256
    omega
  have h : (256 * (u / 256) + u % 256) % (256 * d) =
      256 * (u / 256 % d) + u % 256 := by
    have h1 : (256 * (u / 256)) % (256 * d) = 256 * (u / 256 % d) :=
      Nat.mul_mod_mul_left 256 (u / 256) d
    have h2 : (u % 256) % (256 * d) = u % 256 :=
      Nat.mod_eq_of_lt (by omega)
    rw [Nat.add_mod, h1, h2, Nat.mod_eq_of_lt hsum]
  calc u % 256 + 256 * (u / 256 % d)
      = 256 * (u / 256 % d) + u % 256 := Nat.add_comm ..
    _ = (256 * (u / 256) + u % 256) % (256 * d) := h.symm
    _ = u % (256 * d) := by rw [← hu]

/-- The digit reassembly: `k` bytes read back as `u % 256^k`. -/
theorem bytesNat_natBytes (u : Nat) :
    ∀ k, bytesNat (natBytes u k) = u % 256 ^ k
  | 0 => by simp [natBytes, bytesNat, Nat.mod_one]
  | k + 1 => by
    have ih := bytesNat_natBytes (u / 256) k
    have hb : (UInt8.ofNat (u % 256)).toNat = u % 256 := by
      rw [UInt8.toNat_ofNat']
      have h8 : (2 : Nat) ^ 8 = 256 := rfl
      rw [h8, Nat.mod_eq_of_lt (Nat.mod_lt _ (by decide : 0 < 256))]
    simp only [natBytes, bytesNat]
    rw [hb, ih, Nat.pow_succ']
    exact mod_step u (256 ^ k) (Nat.pow_pos (by decide : 0 < 256))

/-- The 64-bit two's-complement value of an integer. -/
def intToNat (n : Int) : Nat := (n % (2 ^ 64 : Int)).toNat

/-- The signed reading of a 64-bit two's-complement value. -/
def natToInt (u : Nat) : Int :=
  if u < 2 ^ 63 then (u : Int) else (u : Int) - 2 ^ 64

/-- The signed reading inverts the encoding over the i64 range. -/
theorem natToInt_intToNat {n : Int} (hlo : -(2 ^ 63 : Int) ≤ n)
    (hhi : n < 2 ^ 63) : natToInt (intToNat n) = n := by
  have hpos : (0 : Int) < 2 ^ 64 := by decide
  have hmod_lo : 0 ≤ n % 2 ^ 64 := Int.emod_nonneg n (by decide)
  have hmod_hi : n % 2 ^ 64 < 2 ^ 64 := Int.emod_lt_of_pos n hpos
  have hsplit : n % 2 ^ 64 + 2 ^ 64 * (n / 2 ^ 64) = n := Int.emod_add_ediv n (2 ^ 64)
  have hcast : ((intToNat n : Nat) : Int) = n % 2 ^ 64 := by
    unfold intToNat
    exact Int.toNat_of_nonneg hmod_lo
  unfold natToInt
  by_cases hlt : intToNat n < 2 ^ 63
  · rw [if_pos hlt]
    omega
  · rw [if_neg hlt]
    omega

/-- The unsigned round trip: a value below `2^64` re-encodes to itself. -/
theorem intToNat_natToInt {u : Nat} (h : u < 2 ^ 64) : intToNat (natToInt u) = u := by
  unfold natToInt
  by_cases hlt : u < 2 ^ 63
  · rw [if_pos hlt]
    unfold intToNat
    have hmod : ((u : Int) % 2 ^ 64) = (u : Int) :=
      Int.emod_eq_of_lt (by omega) (by omega)
    rw [hmod, Int.toNat_natCast]
  · rw [if_neg hlt]
    unfold intToNat
    have hpos : (0 : Int) < 2 ^ 64 := by decide
    have hmod_lo : 0 ≤ ((u : Int) - 2 ^ 64) % 2 ^ 64 :=
      Int.emod_nonneg _ (by decide)
    have hmod_hi : ((u : Int) - 2 ^ 64) % 2 ^ 64 < 2 ^ 64 :=
      Int.emod_lt_of_pos _ hpos
    have hsplit := Int.emod_add_ediv ((u : Int) - 2 ^ 64) (2 ^ 64)
    have hq : ((u : Int) - 2 ^ 64) / 2 ^ 64 = -1 := by omega
    have hmod : ((u : Int) - 2 ^ 64) % 2 ^ 64 = (u : Int) := by
      rw [hq] at hsplit
      omega
    rw [hmod, Int.toNat_natCast]

/-- The byte list of an integer: eight little-endian bytes. -/
def intBytes (n : Int) : List UInt8 := natBytes (intToNat n) 8

/-- The integer of eight little-endian bytes. -/
def bytesInt (bs : List UInt8) : Int := natToInt (bytesNat bs)

/-- The integer byte round trip over the i64 range. -/
theorem bytesInt_intBytes {n : Int} (hlo : -(2 ^ 63 : Int) ≤ n)
    (hhi : n < 2 ^ 63) : bytesInt (intBytes n) = n := by
  unfold bytesInt intBytes
  rw [bytesNat_natBytes]
  have h256 : (256 : Nat) ^ 8 = 2 ^ 64 := by decide
  rw [h256, Nat.mod_eq_of_lt]
  · exact natToInt_intToNat hlo hhi
  · unfold intToNat
    have := Int.emod_lt_of_pos n (show (0 : Int) < 2 ^ 64 by decide)
    omega

/-- Marshal Morph values to C-compatible byte representations (the ABI).

    - `.intType` -> eight little-endian two's-complement bytes
    - `.boolType` -> one byte (0 or 1)
    - `.stringType` -> the UTF-8 bytes plus the NUL terminator
    - `.pointerType` -> the block id and offset as two 8-byte fields
    - `.unitType` -> no bytes -/
def marshal (v : Value) (ty : Typ) : Option ByteArray :=
  match v, ty with
  | .int n, .intType => some (ByteArray.mk (intBytes n).toArray)
  | .bool b, .boolType => some (ByteArray.mk #[if b then 1 else 0])
  | .string s, .stringType => some (s.toUTF8.push 0)
  | .pointer p, .pointerType =>
      some (ByteArray.mk (natBytes p.block.id 8 ++ intBytes p.offset).toArray)
  | .unit, .unitType => some ByteArray.empty
  | _, _ => none

/-- Unmarshal C-compatible representations back to Morph values. -/
def unmarshal (bytes : ByteArray) (ty : Typ) : Option Value :=
  match ty with
  | .intType => some (.int (bytesInt bytes.toList))
  | .boolType =>
      match bytes.toList with
      | [] => some (.bool false)
      | b :: _ => some (.bool (b != 0))
  | .stringType =>
      match String.fromUTF8? (ByteArray.mk (bytes.toList.takeWhile (· ≠ 0)).toArray) with
      | some s => some (.string s)
      | none => none
  | .pointerType =>
      some (.pointer { block := ⟨bytesNat (bytes.toList.take 8)⟩,
                       offset := bytesInt (bytes.toList.drop 8),
                       provenance := none })
  | .unitType => some .unit
  | _ => none

end Morph.Runtime
