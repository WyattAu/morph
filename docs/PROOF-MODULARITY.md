# Proof modularity plan: elaboration isolation for Morph

> Status: PROPOSED (2026-12-21). Canon: LEAN-PKG LP-9..LP-13 in
> `engineering-standards/docs/lean-pkg.md` and ADR-0048 there. This
> document is the Morph adoption plan, not a second standard.

## Why

A Lean build re-elaborates at **module** granularity. Editing any line of
a module re-elaborates it, and any change to its olean invalidates every
transitive importer. Proof irrelevance is a property of the logic, not of
Lake's content-hash invalidation, so the build cannot see that only a
proof term changed.

The target invariant: **a proof edit re-elaborates exactly one module**.
A statement edit is a breaking change and may re-elaborate downstream.

## Status (2026-12-22)

Phase 1 is complete: LP-9 is zero for Morph (no production module imports a
proof module), merged in PRs #2..#4 and verified by the oracle.

Phase 2 is underway: `StoreTyping`, `Equations`, `Fragments`, `TopLevel`,
`Oracle` and `Evidence` are split and merged; `Merge` is in review (#11).
Every split preserves the declaration count exactly and is CI-verified.

The remaining over-budget proof modules fall into two classes, measured on
2026-12-22 by the largest single declaration in each file:

| Class | Files (lines, declarations) | Work unit |
|---|---|---|
| Splittable by file surgery (max declaration <= 400) | Infra (2877, 43), LoopLookup (1466, 19), Agree (980, 31) | one PR per file |
| Needs proof refactoring (one declaration > 400) | LoopBodyRun (4420), BindArm (2868), Total (2413), ArmTotal (1878), IfTotal (1807), WhileLoop (1638), Spine (1523), ArmContinued (1331), ArmBroke (1220), Correct (679), Progress (671), Preservation (653), AgreeGeneral (404) | one theorem at a time, via `proof-loop.sh` |

A file split cannot fix the second class: moving files never shortens a
single proof. Those are a different kind of work (extracting helper lemmas
from one long induction) and belong to the proof loop, not to module
surgery.

Nor do splits reduce the cascade budget: every new module joins every
downstream cascade. `Morph.Core`'s cascade was 215 of 333 modules before the
LP-10 splits and 249 of 367 after them. LP-11 (aggregator unwind) is the
only phase that reduces it; LP-10 trades a smaller re-elaboration unit for a
larger module count.

## Measured baseline (2026-12-21)

Tool: `scripts/lean-import-graph.py` (vendored from
`engineering-standards/scripts/lean-import-graph.py` at commit `9084e65`).

| Metric | Value |
|---|---|
| Modules | 333 |
| Internal import edges | 692 |
| External dependency roots | 6 |
| Worst cascade | `Morph.Core`: 215 modules (65% of the package) |
| Second / third | `Morph.Syntax` 167, `Morph.Specs.TypeSystem.Spec` 133 |
| Modules over 400 / 800 / 2000 lines | 80 / 38 / 9 |
| Proof layer | 32 modules, 40,581 lines |
| Proof modules over 400 / 2000 lines | 23 / 7 |
| Worst proof module | `Morph.Proofs.Branch.LoopBodyRun` 4466 lines |
| Production imports of proof modules (LP-9) | 28 |
| Proof imports of aggregator modules (LP-11) | 78 |
| Cross-domain proof imports (LP-11) | 1 (`BorrowHeap.Agreement` -> `Memory.Safety`) |

Proof layer by domain:

| Domain | Modules | Lines |
|---|---|---|
| Branch | 20 | 31,984 |
| Call | 3 | 3,345 |
| TypeSoundness | 4 | 2,950 |
| Memory | 3 | 2,131 |
| BorrowHeap | 1 | 168 |
| root | 1 | 3 |

Concrete cost of one edit, by affected-set size:

| Edit | Modules rebuilt |
|---|---|
| `Morph/Core.lean` | 216 of 333 |
| `Morph/Proofs/Branch/Fuel.lean` | 24 of 333 |
| `clawdius-spec` any module | 1 of 23 |

`Fuel.lean` is 110 lines and rebuilds 24 modules because 23 sibling proofs
import it. That is the gap this plan closes.

## Diagnosis: two distinct causes

1. **Definitions and lemmas needed by production are buried in proof
   modules.** `Morph.Proofs.Memory.Safety` declares no definitions, only
   24 theorems and 1 lemma, yet `MIRStore`, `ActorStore`, `ClifStore` and
   `Frontend/HIRStore` import it (for example `MIRStore` cites
   `castAt_heapSafe`). Production then inherits the entire upstream of
   `Safety`.
2. **Capstones are consumed as utilities.** `Morph/HIRToMIRBranch.lean` is
   235 lines and zero declarations: an import-only monolith. It imports
   19 proof modules and is imported by `Driver`, `ClifCfgEncode` and
   `Proofs/Branch/Evidence`. `Branch/Infra` is an aggregator that other
   proofs import.

## Target layering

Per domain, the shape LEAN-PKG LP-9 asks for:

```
Morph/<Domain>/
  Defs.lean        types, data, theorem STATEMENTS   <- production imports this
  Lemmas.lean      light facts proved from Defs       <- production may import
  Proofs/
    <Family>.lean  one theorem family, imports Defs + Lemmas
  Soundness.lean   capstone: imports the proofs, imported by nothing but Main
```

Rules:

- Production imports `Defs`/`Lemmas` only. It never imports a module under
  `Proofs/`.
- A proof module imports its domain interface and same-domain proof
  modules. Cross-domain facts move to an interface or a shared package.
- An aggregator is a capstone: nothing above it.
- One module, one theorem family, at most 400 lines in the proof layer.

## Phases

Each phase is one PR and is verified by the affected-set build in CI, not
by a local Lean run (Lean does not run on the workstation; use
`scripts/proof-loop.sh` on hosting01 when a local loop is needed).

### Phase 0: CI affected set (landed with this document)

`lean-build.yml` computes the affected set on pull requests
(`scripts/lean-import-graph.py --changed`) and builds only those modules;
push to main still builds the full `Morph` and `Morph.Tests`. The `.lake`
cache already keys on `lean-toolchain`, `lakefile.lean` and
`lake-manifest.json`.

Done when: a PR editing one proof module builds its affected set, and the
log shows the module count.

### Import-boundary gate

`scripts/check-import-boundaries.py` turns the invariants above into a
blocking CI check: no import cycles, no production-to-proof edges
(LP-9), no transitive `Morph.Specs` → proof reachability, test modules
remain leaves (LP-15), no umbrella-root imports, and no module exceeds
25 direct internal imports. LP-11 debt (proof aggregators imported by
other proofs, cross-domain proof imports, and tiny wide-fan-out stubs)
is reported as advisory; `--strict` promotes it to a failure when the
aggregator unwind lands.

### Phase 1: LP-9 leaks, lowest risk first

1. **Store family.** Extract the statements the stores cite (starting
   with `castAt_heapSafe`) into an interface upstream of both `Safety`
   and the stores, and have `Safety` prove them from it. Verify: the
   affected set of a `Safety` proof edit no longer contains `MIRStore`,
   `ActorStore`, `ClifStore` or `Frontend/HIRStore`.
2. **HIRToMIRBranch.** It declares nothing. Re-point `ClifCfgEncode` and
   `Driver` at the narrow modules they actually cite, and keep
   `HIRToMIRBranch` as a capstone imported only by `Main` (and by
   `Proofs/Branch/Evidence` until that is split).
3. **StoreTyping.** Decide whether it is production (then its TypeSoundness
   imports become interface imports) or a proof module (then it moves under
   `Proofs/`).

Done when `check-lean-pkg.py` reports no LP-9 finding for Morph outside
test modules and the executable root.

### Phase 2: LP-10 module budget

Split the 23 over-budget proof modules in descending size, one PR per file,
by theorem family. Start with `LoopBodyRun` (4466), `ArmTotal` (3219),
`Infra` (2877). Splitting a proof file does not change statements, so the
only verification needed is that the affected set still builds.

Done when every proof module is at most 400 lines and every module at most
800, or a dated exception is recorded in `AGENTS.md`.

### Phase 3: LP-11 aggregator unwind

`Infra` is both an aggregator and a shared utility. Split it into a shared
`Infra/Defs` and a capstone `Infra` that only the domain capstone imports.
Repeat for each aggregator with proof importers.

Done when no aggregator is imported by another proof module and no proof
module crosses domains.

### Phase 4: LP-13 shared proof packages

Publish a proof package when a second repository needs it. Candidates now:
none (Memory is consumed only inside Morph). The rule is the standard's:
copying a module between repos is a defect; a shared proof becomes
`<domain>-spec` or `<domain>-proofs`, tag-pinned and catalogued in
LEAN-PKG.

## Verification commands

```bash
python3 scripts/check-import-boundaries.py --pkg . --top 15
python3 scripts/lean-import-graph.py --pkg . --top 15
python3 scripts/lean-import-graph.py --pkg . --changed <file> --json
python3 ~/dev/src/github.com/WyattAu/engineering-standards/scripts/check-lean-pkg.py --root ~/dev/src/github.com/WyattAu
```

## Risks

- Splitting proofs can break elaboration in ways only a build sees. Every
  phase goes through CI or `proof-loop.sh`, never an unverified edit.
- The local pre-commit hook runs a full `lake build Morph` before every
  commit. On hosts where Lean is not allowed, commit with `--no-verify`
  and let CI run the same gates; do not leave a local build running.
- The vendored graph script is a projection: canon is the source of truth
  and the copy is re-synced on change (same rule as standards projections).
- Interface extraction is real maintenance. The phases above are ordered so
  each one pays for itself in affected-set reduction before the next.
