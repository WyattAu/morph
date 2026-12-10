# ADR-043: The Reference Lowering — the Store ABI and the CLIF Memory Instructions

## Status

**Proposed** (dated default: if no maintainer call by 2027-01-31, the
default below is ratified by silence and recorded in this file).
Extends ADR-042 (the per-block rights record, whose typed layout this
ADR finally places), ADR-039 (the store evaluator), and ADR-032 (the
Cranelift backend).

## Context

`C1` is the workshop's long pole (`docs/WORKSHOP.md`): the compiler lowers
the I/O subset only, and no reference operation reaches an artifact.
Three facts from the tree:

1. **The model is ready.** `Memory` is the authority (ADR-037), `evalStore`
   evaluates the five ref forms over it (ADR-039), the block carries its
   rights and the cast attenuates them (ADR-042). The one-byte cell is the
   only placeholder left, and ADR-042 explicitly deferred its layout to
   this slice.
2. **The runtime has the store type.** `runtime/src/store.rs` (R1) is the
   Rust mirror of `Memory`: blocks with the three-state bytes, the rights
   record, the checked accessors, `cast`, `free`, and `heap_safe`.
3. **The CLIF model has no memory.** `ClifTarget.Instr` is the pure
   instruction set (`iconst` … `call`, `constBytes`); the MIR's `.alloc`,
   `.load`, `.store`, `.free` have no CLIF lowering, and the encoder
   refuses them (`instrEncode (.load …) = none`).

A reference operation cannot be a raw CLIF `load`/`store` over flat
memory: the authority is the store *with rights*, and a flat-memory
lowering would lose exactly the invariants ADR-042 proved.

## Decision

**A reference is a block id (an i64) and the store lives in the runtime;
the artifact calls the runtime's store functions.**

1. **The ABI.** References are `BlockId`s in the existing i64 register
   class; the five operations are runtime calls, in the same shape as the
   existing builtin calls (`morph_print_*`):
   `morph_ref_create(size) -> i64`, `morph_ref_load(id, offset) -> i64`,
   `morph_ref_store(id, offset, value) -> i32` (0 = refused),
   `morph_ref_free(id) -> i32`, `morph_ref_cast(id, cap) -> i32`.
2. **The runtime store is global** (`Mutex<Store>` behind a `OnceLock`),
   the first-slice choice: the actor step is sequential in the model, and a
   per-fiber store would change every function signature. The mutex is the
   concurrency refinement's obligation, documented here, not hidden.
3. **The CLIF model gains the MIR's memory instructions** as *call-shaped*
   instructions (`.alloc`, `.load`, `.store`, `.free` naming the runtime
   symbol), not new machine ops: the step already models resolved calls, so
   the simulation lemmas extend by one case each rather than a new
   instruction semantics. The store-threaded step
   (`stepStore : Store -> Env -> Instr -> Option (Store × Env)`) is added
   beside the pure `step`; the pure theorems keep their scope.
4. **The typed cell** (ADR-042's deferral): the per-block cell type is the
   block's `Typ`, and the layout is the runtime's word layout (8 bytes for
   `int`/pointer/string handles, 1 for `bool`, 0 for unit), computed by one
   `layoutOf : Typ -> Nat × Nat` shared by the model and the driver. The
   first slice keeps the one-byte cell; the typed cell lands when the ABI
   carries the type.
5. **Evidence.** The differential corpus gains store programs (create,
   load, store, free, cast, and the refusal cases), and the runtime's
   `Store` tests are the runtime half. A store program agrees natively
   before any of this is claimed.

## Alternatives

- **Raw CLIF memory over a flat byte array.** Rejected: it drops the
  rights record from the execution path; the OCap noninterference would
  stop being about what runs.
- **Threading the store as a register through every signature.** Rejected
  for the first slice: it changes every function and call, and the model's
  own step is sequential; the global handle keeps the ABI shape. Revisit
  when fibers share the store.
- **Lowering references in the Lean compiler only, without the runtime.**
  Rejected: the artifact must execute; the differential is the evidence.

## Consequences

- `runtime/src/store.rs` gains the extern "C" functions (a new file, so the
  concurrent `ffi.rs` work is not disturbed).
- `ClifTarget` grows four call-shaped memory instructions with their
  store-threaded step; `ClifLower` grows the MIR-to-CLIF arms; `ClifRender`
  the text forms; the Rust driver (`codegen/src/main.rs`) the module
  imports.
- `docs/FREEZE-1.0.md` is untouched: this is post-freeze 1.x work.
- The typed OCap noninterference (M6) becomes statable when (4) lands.
- The `Memory` model's `HeapSafe`, `IdsFresh` and `RightsMono` are the
  store's contract at the boundary; the runtime's `heap_safe` is its mirror.

## Landing plan (the slice order)

1. The runtime ABI over `Store` with its tests (new file).
2. The CLIF memory instructions: the model, the store-threaded step, the
   render/parse round trip.
3. The MIR lowering arms and their agreement lemmas.
4. The driver arms (the Cranelift module imports).
5. The corpus: the store programs, native agreement.
6. The typed cell (ADR-042's layout) once (5) is green.
