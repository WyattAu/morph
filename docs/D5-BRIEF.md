# D-5 decision brief: the 1.0 scope

## For the maintainer's scope call

**The question**: which of the post-freeze landings (2026-12-05 →
2026-12-15, 124 commits) enter 1.0, and which stay 1.x? The default:
everything stays 1.x unless explicitly pulled in.

**Evidence**: `docs/WORKSHOP.md` (the inventory, all items ✅),
`docs/BUILD-FIRST-LEDGER.md` (the per-item records),
`docs/FREEZE-1.0.md` (the freeze list, refreshed at `d7856d8`).

**Gates at the evidence point** (`e5d2f7a`): 50/50 native, 58/58
corpus, 6/6 store rows, 58/58 conformance over 36 features, 0 sorries,
full Lean suite exit 0 (hosting01), all LSP features demonstrated in a
real Neovim session.

## The post-freeze landings, grouped by the D-5 call

### Group A: the store/memory/OCap line (D1-D5)
The model's memory core, the projection bridge, stage-2 NLL, the store
evaluator, the per-block rights record, the cast attenuation, rights
monotonicity, OCap noninterference (both axes), and evaluator-level
`HeapSafe` preservation. These are the Stage-D theorems the roadmap
assigned to Y1 Q2-Q4 — they landed on schedule and are verified.

**D-5 call**: these enter 1.0 only if the frozen surface extends to the
store/memory semantics — otherwise they stay 1.x. The frozen I/O
surface is unchanged either way.

### Group B: the parser/frontend completions
Closures in argument position (C6), nested calls in any argument
position (C7), unary minus (C4), the paren-comma multi-actual call
form (C3), the len/slice builtins (C8). These close parser gaps the
freeze list noted as "do not rely on it" — they now have corpus
coverage and the differential gates re-verified green at every
landing.

**D-5 call**: these are the strongest candidates for pulling into 1.0.
They close parser gaps the freeze list itself flagged, they have
differential coverage, and excluding them means 1.0 ships a language
whose parser accepts less than its own frontend implements.

### Group C: the tooling
The LSP server with diagnostics/hover/go-to-definition (T1, the
editor demo with Neovim), the incremental build cache (C12), the
benchmark suite and dashboard (R6/T6), the diagnostics explainer (C9).

**D-5 call**: tooling is typically outside a language's 1.0 surface —
these stay 1.x without affecting the frozen core.

### Group D: the remaining open item
The `block`/`forLoop` container arms of `evalStore` (the nested-ref
semantics). Eight proof attempts; the mutual-theorem architecture is
designed; the fuel accounting is understood. This is the project's
hardest open proof and the last semantic gap in the store model.

**D-5 call**: the container arms should NOT gate 1.0 — the frozen
surface doesn't cover nested ref semantics, and the placeholder
behavior is documented. They land in 1.x as the model's completion.

## The recommendation

Pull Group B into 1.0 (the parser completions); keep Groups A and C
as 1.x; don't gate on Group D. The 1.0 tag then represents the
verified I/O core + the frontend completions, with the store/memory/
OCap line landing in 1.x as the roadmap's Y1-Q4 → Y2 trajectory.

## Status note (2026-12-19)

The Group D position is amended by the ninth pass's outcome: the block
arm's architecture is proven at the definitions level and the remainder
is a localized tactical fix (the resume recipe in
`docs/BUILD-FIRST-LEDGER.md`). The pre-committed conditional RESOLVED: the block
arm landed green (2026-12-23, merged at `649ce4e`) before the 0.1.0 tag,
so it rides in 1.0; `forLoop` stays 1.x regardless. The "don't gate on
Group D" recommendation held throughout: nothing ever waited on it.
