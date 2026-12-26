# Claims inventory: what Morph asserts, and on what evidence

Every public claim about Morph, mapped to its evidence kind. The kinds,
in descending strength:

- **proved** — a Lean theorem checked by the kernel (0-sorry policy;
  violations fail `lake build` and the CI sorry grep).
- **differential** — byte-for-byte agreement against the Lean oracle,
  executed per commit (corpus, conformance, native, store gates).
- **runtime** — checked while the program runs (assertions, pins,
  executable demos); valuable, but not a proof.
- **trusted** — in the residual trust base (`docs/AUDIT-PACKET-0.1.md` §3);
  improvements are measured by shrinking this list, never by relabelling.

A claim labelled *proved* here must name its theorem. If a row's evidence
changes kind, update the row in the same commit.

## Language semantics

| Claim | Evidence | Anchor |
|---|---|---|
| The Lean evaluator is the specification; `evalStore` agrees with it on ref-free code | proved | `evalStore_frame` / `evalStore_frame_size` (`Morph/StoreEval.lean`) |
| Store-threaded evaluation of ref-free sequences (incl. the landed `block` arm) preserves values and store | proved | frame size form; `evalStore_block_nil/singleton/cons` |
| `forLoop` nested-ref semantics | **trusted (placeholder)** | catch-all delegation; documented in the audit packet §4 — the one knowingly unproved arm |

## Pipeline correctness (supported fragment)

| Claim | Evidence | Anchor |
|---|---|---|
| HIR→MIR lowering preserves straight-line/call-fragment semantics | proved | `compile_total` (`Morph/HIRToMIRTotal.lean`), `lowerCallProg_correct`, `lowerProgramCFG_correct` |
| CLIF emission preserves MIR behaviour on the modelled fragment | proved (model) + differential (native) | `clif_correct` (`Morph/ClifCorrect.lean`); 50/50 native gate |
| The Cranelift backend (trusted Rust codegen) emits code matching the model | differential | `tests/codegen/native.sh` 50/50; corpus 58/58 |
| The Rust parser accepts exactly the intended surface syntax | differential | conformance 58/58 over 36 features (`tests/codegen/conformance.sh`); parser itself trusted |

## Memory, borrowing, capabilities

| Claim | Evidence | Anchor |
|---|---|---|
| Allocations/frees/writes/casts and store steps preserve `HeapSafe` | proved | `Morph/MemoryLemmas.lean`, `Morph/ClifStore.lean` (`stepStore` preservation) |
| The executable borrow checker is sound (accepted ⇒ invariant preserved) | proved | `Borrows_preserves_WFBorrow2`, `borrowCheckInstr_bridge`, `borrowCheckInstr_sound`, `borrowCheckSeq_sound` (`Morph/Borrows.lean`); checker-agreement pins there. Note: the Rust compiler has no borrow checker (only the `BorrowCap` instruction) — the checker lives in Lean |
| Borrow-checker completeness (accepts all safe programs) | **not claimed** | — |
| Low/external observers cannot distinguish hidden-state differences (full policy) | proved | `evalStore_low_agree_full` (+ size form with block case) |
| Taint noninterference for the first-order fragment | proved | `eval_low_agree` (`Morph/Noninterference.lean`) |
| OCap noninterference (no ambient authority) | proved | `Morph/StoreEval.lean` OCap section (ADR-041 step 3) |
| The reference pipeline (source → store evaluator → CLIF → native) agrees | differential | store gate 8/8 incl. adversarial rows (`tests/codegen/store-native.sh`) |

## Process claims

| Claim | Evidence | Anchor |
|---|---|---|
| Zero `sorry` in `Morph/` | runtime (CI grep gate) | `.github/workflows/lean-build.yml` sorry check |
| Statement drift is detected | runtime (hash gate) | `scripts/lean-statement-hash.py` + `lean-statement-manifest.json` |
| Import boundaries hold (no cycles, no production→proof, no Specs→proofs transitive, fan-out budget) | runtime (static gate) | `scripts/check-import-boundaries.py` (LP-11 debt advisory, listed there) |
| Workshop inventory complete (41/41) | differential | `docs/WORKSHOP.md` + the gates above |
| LSP diagnostics/hover/go-to-definition work | runtime (demonstrated) | `docs/LSP-DEMO.md` Neovim session |
| The Lean toolchain, Lake, Cranelift, Rust runtime, and host allocator behave as modelled | **trusted** | audit packet §3; differential gates are the mitigation, not a proof |

## Maintenance rule

When a claim's evidence changes (proof landed, gate added, placeholder
closed), update its row here in the same commit. The inventory is the
audit packet's machine-checkable companion: §3 of the packet enumerates
the trust base in prose; this file binds each sentence to a theorem, a
gate command, or an explicit *trusted* label.
