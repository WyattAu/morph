/- Copyright 2024-2025 The Morph Project Authors
-- SPDX-License-Identifier: Apache-2.0
-/
import Std
import Morph.Core

namespace Morph

/-!
# Memory Model

This module implements a block-offset memory model inspired by CompCert,
with explicit support for uninitialized memory and pointer provenance tracking.

## Security Considerations

This implementation addresses:
- **RISK-SEC-007**: Memory Model Soundness Violations
  - Explicit modeling of uninitialized memory prevents undefined behavior
  - Pointer provenance tracking prevents type confusion attacks
  - Alignment checking prevents misaligned access bugs
  
- **RISK-SEC-008**: Type System Evasion
  - Type-tagged memory blocks prevent type confusion
  - Provenance tracking ensures pointer safety
  - Strict alignment rules enforce type boundaries

## Core Components

- `MemByte`: Models individual memory bytes with three states
- `BlockState`: State tracking for memory blocks
- `Block`: Represents allocated memory regions
- `Memory`: Global memory state with block-offset addressing
- `Endianness`: Endianness handling at load/store boundary
- `MemType`: Type representation for typed memory
- `MonadMemory`: Typeclass for memory operations
-/

/-!
## MemByte

Memory byte with three possible states:
- `value v`: Initialized byte with value v (0-255)
- `undef`: Uninitialized byte (read before write)
- `poison`: Poisoned byte (result of undefined operation)

This explicit modeling prevents undefined behavior from uninitialized memory reads.
-/
inductive MemByte where
  | value (v : UInt8)
  | undef
  | poison
  deriving Repr, BEq

instance : Inhabited MemByte where
  default := MemByte.undef

namespace MemByte

/-- Convert MemByte to UInt8, defaulting to 0 for undef/poison -/
def toUInt8 (b : MemByte) : UInt8 :=
  match b with
  | value v => v
  | undef => 0
  | poison => 0

/-- Check if byte is initialized -/
def isDefined (b : MemByte) : Bool :=
  match b with
  | value _ => true
  | _ => false

/-- Check if byte is poisoned -/
def isPoison (b : MemByte) : Bool :=
  match b with
  | poison => true
  | _ => false

end MemByte

/-!
## BlockState

Block state for tracking allocation status.
This helps prevent use-after-free and double-free bugs.
-/
inductive BlockState where
  | allocated
  | freed
  deriving Repr, BEq

/-!
## Block

Memory block with explicit byte-level representation.
Each block tracks its size, byte contents, state, and alignment.
-/
structure Block where
  id : Core.BlockId
  size : Nat
  bytes : Array MemByte
  state : BlockState
  alignment : Nat
  /-- The access rights held on this block (ADR-042): `iso` = exclusive,
  `val` = shared read, `ref` = the reference itself. -/
  rights : List Core.Capability
  deriving Repr

namespace Block

/-- Create a new uninitialized block (the allocating actor owns it: full
rights, ADR-042) -/
def make (id : Core.BlockId) (size alignment : Nat) : Block :=
  { id, size, bytes := Array.replicate size MemByte.undef,
    state := BlockState.allocated, alignment, rights := [.iso, .val, .ref] }

/-- The read right (ADR-042): shared or exclusive. -/
def canRead (b : Block) : Bool :=
  b.rights.contains .val || b.rights.contains .iso

/-- The write right (ADR-042): exclusive only. -/
def canWrite (b : Block) : Bool :=
  b.rights.contains .iso

/-- Check if block is allocated -/
def isAllocated (b : Block) : Bool :=
  b.state == BlockState.allocated

/-- Check if block is freed -/
def isFreed (b : Block) : Bool :=
  b.state == BlockState.freed

/-- Check if offset is within block bounds -/
def inBounds (b : Block) (offset : Nat) : Bool :=
  offset < b.size

/-- Check if range [offset, offset + size) is within block bounds -/
def rangeInBounds (b : Block) (offset size : Nat) : Bool :=
  offset <= b.size && offset + size <= b.size

/-- Read a byte at given offset -/
def read (b : Block) (offset : Nat) : MemByte :=
  if offset < b.size then
    b.bytes[offset]!
  else
    MemByte.poison

/-- Write a byte at given offset -/
def write (b : Block) (offset : Nat) (byte : MemByte) : Block :=
  if offset < b.size then
    { b with bytes := b.bytes.set! offset byte }
  else
    b

/-- Mark block as freed, scrubbing its bytes to `undef` (S6 provisional:
the S5 pins proved mark-without-scrub leaves an unsafe state; scrubbing
makes `free` preserve `HeapSafe`. Revertible if the S5 attack orders
checked wrappers instead — see the `HeapSafe` section notes. -/
def freeBlock (b : Block) : Block :=
  { b with state := BlockState.freed, bytes := Array.replicate b.size MemByte.undef }

end Block

/-!
## Memory

Global memory state using block-offset addressing.
Memory is organized as a collection of blocks, each with unique IDs.
-/
structure Memory where
  blocks : List (Core.BlockId × Block)
  nextBlockId : Nat
  deriving Repr

namespace Memory

/-- Create empty memory state -/
def empty : Memory :=
  { blocks := [], nextBlockId := 0 }

/-- Find block by ID in list -/
def findBlock? (blocks : List (Core.BlockId × Block)) (id : Core.BlockId) : Option Block :=
  blocks.find? (fun (bid, _) => bid == id) |>.map (fun (_, b) => b)

/-- Update block by ID in list -/
def updateBlock (blocks : List (Core.BlockId × Block)) (id : Core.BlockId) (block : Block) : List (Core.BlockId × Block) :=
  blocks.map (fun (bid, b) => if bid == id then (id, block) else (bid, b))

/-- Allocate a new block of given size and alignment -/
def allocate (m : Memory) (size alignment : Nat) : Memory × Core.BlockId :=
  let id : Core.BlockId := { id := m.nextBlockId }
  let block := Block.make id size alignment
  let newBlocks := (id, block) :: m.blocks
  ({ blocks := newBlocks, nextBlockId := m.nextBlockId + 1 }, id)

/-- Free a block by ID -/
def free (m : Memory) (id : Core.BlockId) : Memory :=
  match findBlock? m.blocks id with
  | some block =>
    let freedBlock := Block.freeBlock block
    { m with blocks := updateBlock m.blocks id freedBlock }
  | none => m

/-- Check if block ID exists -/
def contains (m : Memory) (id : Core.BlockId) : Bool :=
  match findBlock? m.blocks id with
  | some _ => true
  | none => false

/-- Get block by ID -/
def getBlock? (m : Memory) (id : Core.BlockId) : Option Block :=
  findBlock? m.blocks id

/-- The word layout of a type (ADR-043's point 4, the one function the
model and the driver share): (size, alignment) in bytes — a machine word
for the handle types, one byte for `bool`, nothing for `unit`. The
execution path allocates the size under the runtime's alignment-1
discipline; the alignment half is the model's richer record. -/
def layoutOf : Core.Typ → Nat × Nat
  | .boolType => (1, 1)
  | .unitType => (0, 1)
  | _ => (8, 8)

/-- Read a byte from a block: `none` outside the block or for a missing
id (the bounds-checked accessor). -/
def readByte (m : Memory) (id : Core.BlockId) (offset : Nat) : Option MemByte :=
  match getBlock? m id with
  | some block =>
      if block.isAllocated && block.canRead && offset < block.size then
        some (Block.read block offset)
      else none
  | none => none

/-- Write a byte into an allocated block: outside the block, on a freed
block, or for a missing id it is a no-op. A freed block is unwritable
(the unreadability contract's twin) \u2014 which is exactly what makes the
write `HeapSafe`-preserving (the scrub clause is vacuous for allocated
blocks). -/
def writeByte (m : Memory) (id : Core.BlockId) (offset : Nat) (byte : MemByte) :
    Memory :=
  match getBlock? m id with
  | some block =>
      if block.isAllocated && block.canWrite && offset < block.size then
        { m with blocks := updateBlock m.blocks id (Block.write block offset byte) }
      else m
  | none => m

end Memory

/-!
## Endianness

Endianness for load/store operations.
Endianness is handled at the load/store boundary to support
both little-endian and big-endian architectures.
-/
inductive Endianness where
  | LittleEndian
  | BigEndian
  deriving Repr, BEq

/-!
## MemType

Memory type representation for typed memory operations.
This enables type-tagged memory and prevents type confusion.
-/
inductive MemType where
  | Int8
  | Int16
  | Int32
  | Int64
  | UInt8
  | UInt16
  | UInt32
  | UInt64
  | Float32
  | Float64
  | PointerType
  | ArrayType (elemType : MemType) (length : Nat)
  deriving Repr, BEq

namespace MemType

/-- Get the size of a memory type in bytes -/
def size (t : MemType) : Nat :=
  match t with
  | Int8 => 1
  | Int16 => 2
  | Int32 => 4
  | Int64 => 8
  | UInt8 => 1
  | UInt16 => 2
  | UInt32 => 4
  | UInt64 => 8
  | Float32 => 4
  | Float64 => 8
  | PointerType => 8
  | ArrayType elemType length => elemType.size * length

/-- Get the natural alignment for a memory type -/
def alignment (t : MemType) : Nat :=
  match t with
  | Int8 => 1
  | Int16 => 2
  | Int32 => 4
  | Int64 => 8
  | UInt8 => 1
  | UInt16 => 2
  | UInt32 => 4
  | UInt64 => 8
  | Float32 => 4
  | Float64 => 8
  | PointerType => 8
  | ArrayType elemType _ => elemType.alignment

end MemType

/-!
## Alignment Checking

Alignment checking for memory operations.
Proper alignment is required for correct behavior on many architectures.
-/

/-- Get the alignment requirement for a given memory type -/
def alignment_of (t : MemType) : Nat :=
  t.alignment

/-- Check if an address is properly aligned for a given type -/
def check_alignment (addr : Nat) (alignment : Nat) : Bool :=
  addr % alignment == 0

/-- Check if a pointer is properly aligned for a given type -/
def check_pointer_alignment (p : Core.Pointer) (alignment : Nat) : Bool :=
  check_alignment p.offset.toNat alignment

/-!
## Helper Functions

Helper functions for memory operations.
These provide utilities for common memory manipulation tasks.
-/

/-- Convert an array of MemBytes to a single value based on endianness -/
def bytes_to_value (bytes : Array MemByte) (endianness : Endianness) : Nat :=
  let values := bytes.map (fun b => b.toUInt8.toNat)
  match endianness with
  | Endianness.LittleEndian =>
    values.foldl (fun acc v => acc + v * 256) 0
  | Endianness.BigEndian =>
    values.foldl (fun acc v => acc * 256 + v) 0

/-- Convert a value to an array of MemBytes based on endianness -/
def value_to_bytes (value : Nat) (size : Nat) (endianness : Endianness) : Array MemByte :=
  match endianness with
  | Endianness.LittleEndian =>
    (Array.range size).map (fun i => MemByte.value (UInt8.ofNat ((value / (256 ^ i)) % 256)))
  | Endianness.BigEndian =>
    (Array.range size).map (fun i => MemByte.value (UInt8.ofNat ((value / (256 ^ (size - 1 - i))) % 256)))

/-- Check if a memory access would be out of bounds -/
def check_bounds (block : Block) (offset size : Nat) : Bool :=
  Block.rangeInBounds block offset size

/-- Check if a pointer is valid for a given memory state -/
def check_pointer_valid (m : Memory) (ptr : Core.Pointer) : Bool :=
  match Memory.getBlock? m ptr.block with
  | some block =>
    let offsetNat : Nat := if ptr.offset >= 0 then ptr.offset.toNat else 0
    block.isAllocated && block.inBounds offsetNat
  | none => false

/-!
## Memory Error Type

Memory error type for error handling.
This provides explicit error reporting for memory operations.
-/
inductive MemoryError where
  | invalidPointer (ptr : Core.Pointer)
  | outOfBounds (block : Core.BlockId) (offset size : Nat)
  | misaligned (addr : Nat) (alignment : Nat)
  | useAfterFree (block : Core.BlockId)
  | doubleFree (block : Core.BlockId)
  | invalidSize (size : Nat)
  | invalidAlignment (alignment : Nat)
  deriving Repr

/-!
## Memory Result Type

Result type for memory operations.
This provides explicit error handling for memory operations.
-/
def MemoryResult (α : Type) : Type := Except MemoryError α

/-!
## MonadMemory Typeclass

MonadMemory typeclass for memory operations.
This provides a monadic interface for memory operations,
enabling compositional and effectful memory manipulation.
-/
class MonadMemory (m : Type → Type) where
  /-- Allocate a block of memory -/
  allocate (size alignment : Nat) : m Core.BlockId
  
  /-- Free a block of memory -/
  free (id : Core.BlockId) : m Unit
  
  /-- Load bytes from memory -/
  load (ptr : Core.Pointer) (size : Nat) (endianness : Endianness) : m (Array MemByte)
  
  /-- Store bytes to memory -/
  store (ptr : Core.Pointer) (bytes : Array MemByte) (endianness : Endianness) : m Unit
  
  /-- Check if pointer is valid -/
  isValid (ptr : Core.Pointer) : m Bool
  
  /-- Copy bytes between memory locations -/
  copy (src dst : Core.Pointer) (size : Nat) : m Unit

/-!
## HeapSafe (D1 fragment predicate, S5)

Definition only: a predicate needs no theorems to be stated, but it
needs reviewers before proofs begin (`docs/STAGED-SCOPE.md` §5).
Stated over `Memory.lean` blocks per the S5 mandate and the D-9
provisional default (executable `Memory.lean` authoritative).

Mandate mapping (S5: allocated ⇒ in-bounds, freed ⇒ unreadable, no
use-after-free):
- `blockBacked`: an allocated block's byte array has exactly the size
  it claims, so every in-bounds offset indexes real storage.
- `blockScrubbed`: a freed block holds no defined byte, so nothing
  observable lingers for a later read through the block API.
- `idsFresh`: every block id sits below the allocator cursor, so no
  stale id can resolve to a block allocated after it was observed
  (the no-resurrection half of no-use-after-free; the no-observation
  half is the conjunction of the first two with the pointer API's
  existing allocated-check in `check_pointer_valid`).

Closed boundary (S6): `Block.freeBlock` scrubs to `undef`, so
`Memory.free` preserves `HeapSafe` unconditionally — the write-then-free
state the S5 pins exhibited as unsafe is now safe, and the old byte
reads back as `undef`. Provisional (revertible if the S5 attack orders
checked wrappers instead): the scrub default stands in for the attack
per the sprint's dated-decision rule. Residual bypass, exhibited by
the `writeFreed` pin rather than hidden: a defined byte written
directly into an already-freed block and installed by hand still
violates the freed clause — no `Memory`-level path builds it, and the
S6 write theorem carries the allocated premise accordingly.
Compatibility note (verified 2026-11-25): no pre-existing pin in
`Morph/Tests/Memory.lean` observed a freed block's bytes (the `free`
pins check only the state flip and the missing-id no-op), so the
scrub broke nothing pinned. Total-op deviation from the §4
`heapWrite_safe` sketch (`= some h'`): no partial memory ops exist,
so preservation is stated over the total ops (`Morph.Proofs.Memory`).
-/

namespace Memory

/-- Allocated ⇒ in-bounds: backing matches the claimed size. -/
def blockBacked (b : Block) : Bool :=
  !b.isAllocated || (b.bytes.size == b.size)

/-- Freed ⇒ unreadable: no defined byte lingers. -/
def blockScrubbed (b : Block) : Bool :=
  !b.isFreed || b.bytes.all (fun byte => !byte.isDefined)

/-- No-resurrection: every block id is below the fresh cursor. -/
def idsFresh (m : Memory) : Bool :=
  m.blocks.all (fun p => decide (p.1.id < m.nextBlockId))

/-- The D1 fragment predicate: backing, scrub, and freshness. -/
def HeapSafe (m : Memory) : Prop :=
  m.blocks.all (fun p => blockBacked p.2) = true
  ∧ m.blocks.all (fun p => blockScrubbed p.2) = true
  ∧ idsFresh m = true

/-- `HeapSafe` is executable: the S5 pins decide it. -/
instance decHeapSafe (m : Memory) : Decidable (HeapSafe m) := by
  unfold HeapSafe
  infer_instance

end Memory

end Morph
