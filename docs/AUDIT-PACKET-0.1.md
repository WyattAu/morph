# External audit packet — Morph 0.1.0

Review scope for an outside auditor. All claims below reproduce from a clean
checkout (see §5). Metrics re-verified S9 (2026-11-25) via
`scripts/regression-snapshot.sh` (see §5); the snapshot JSON for the
pinned commit is committed in-tree under `.reports/regression/` and ships
with the release materials (see `docs/AUDIT-INVITES-0.1.md`).

> **2026-12-19 refresh**: the Stage D store/memory/OCap line landed after
> S9 (M3's two-axis OCap noninterference, M7's borrow-soundness
> decomposition, the store evaluator and its agreement theorems, the LSP,
> the debugging surfaces). §3 gains the added surface's trust base and §4
> its known issues, in the enumerate-and-demonstrate format
> (`docs/RATTLE-ANALYSIS.md` records the external comparison that
> motivated the format). The S9 metrics stand for the pipeline core; the
> Stage D gates (58/58 conformance, 8/8 store rows, 0 sorries, full Lean
> suite exit 0) are re-verified per landing in
> `docs/BUILD-FIRST-LEDGER.md`.

## 1. What is being audited

The `morph` CLI and the verified pipeline behind it: surface source text in,
evaluated result out. The release surface is `CHANGELOG.md` 0.1.0; the
compatibility promises are `STABILITY.md`.

## 2. What is proved (and where)

- **Totality.** The parser (`Morph/Frontend/*`, loops 9/39), the direct
  evaluator (`Morph.Executable`, loop 38), and both statement interpreters
  (`Morph.Interp`, `Morph.Frontend.HIRInterp`) are proved total: failure is
  an `Outcome` value, never a crash or divergence.
- **Agreement.** HIR lowering agrees with direct evaluation on the
  first-order fragment (`Morph.Frontend.HIRInterp`: the `agreeBoth`
  triple — statements, `while` runs, match-arms — plus whole-program
  `runHIRProgram_preservation`, loops 88/112). Loop 112 added HIR
  `Stmt.ifStmt`/`Stmt.matchStmt` with 1:1 lowering; `doWhile`/`forLoop`
  stay rejected with pinned theorems and a recorded desugar-faithfulness
  analysis (`HARD-GATES.md` G-6, loop 115).
- **HIR→MIR bridge.** `Morph/HIRToMIRCorrect.lean` (loops 139–142)
  connects the HIR evaluator to the MIR executor on the straight-line
  fragment: `lower_correct` (expressions), `lowerStmts_correct`
  (statements, carrying the environment relation and store preservation),
  `compile_correct` and `compile_correct_env` (programs: `lowerProgram`
  accepting a program whose emitted instructions run implies `execFunc`
  returns the HIR value and the final environment agrees on every binding,
  not just the result register). `lower_total` and `lower_total_lit` are
  the converse at expression level: if the HIR evaluates, the emitted
  code runs and leaves the store untouched. **Scope:** `IsStraight` only —
  single function, single block, no calls, no control flow. `lam`, `app`,
  `whileLoop` and `match` are rejected by the lowering, and MIR's `.call`
  rule is `none` (`Morph/MIR.lean`), so no claim is made about functions
  calling functions. Both directions are now stated: the `compile_correct`
  pair takes MIR success and concludes source agreement, while
  `compile_total` (A2 exit, loop 143) takes the source run and concludes
  `execFunc` returns the same value, with no MIR-success hypothesis. What is
  deliberately *not* proved is unconditional machine totality:
  `MIR.evalUnOp`/`evalBinOp` are partial exactly where the HIR oracle is
  (`evalUnop_glue`, `evalBinop_glue`), so a mistyped `unop` stalls both
  sides and an always-runs claim would be false without a typing hypothesis.
  No failure-coincidence claim is made anywhere (per the `ERA2-UNFREEZE`
  safeguard).
- **Type soundness.** Progress + preservation in
  `Morph/Proofs/TypeSoundness/`; bidirectional checking mode
  (`Morph/Specs/TypeSystem/InferenceSound.lean`).
- **Substitution theory.** Simultaneous substitution
  (`Morph/Specs/SimultaneousSubst/`), machine↔relation β-agreement
  (`Morph/Specs/MachineRelation`, loop 10).
- **Spec depth.** 2609 machine-checked theorems repo-wide, 1633 in
  `Specs/`, across 68 spec modules and 313 Lean modules
  (`SPEC_STATUS.md`: 1408 Lemmas theorems, 934 examples — regenerated
deterministically since the `LC_ALL=C` fix), 0 `sorry`, 0 axioms,
  0 build warnings. The loop-17 consolidation
  convention: superseded spec fragments keep a finding record in their
  `Lemmas.lean` rather than being deleted silently.

## 3. Trust base (what the proofs do NOT cover)

- The Lean 4.27 toolchain, mathlib/Batteries/Aesop pins
  (`lakefile.lean`, `lean-toolchain`), and the Lake build itself.
- The *spec text*: Lean `Prop`s state intent. `SPEC_CONTRADICTIONS.md`
  #11 (two overstated `AbiDataRefinement` Props) was **resolved in loop
  111**: `Spec.lean` now states the validated conditional forms, proved
  in `Lemmas.lean`; refutations retained in git history. Auditors should
  still treat mapping-summary ✓ marks as claims, not results, and
  spot-check others — #11 is the precedent for why.
- `morph check` checks elaboration only; checking against an expected type
  needs type-syntax parsing (named future work, `CHANGELOG.md`).
- The Python spec-lint tooling (`scripts/spec_tools/`): 844 tests, 96%
  coverage (snapshot method, S9 2026-11-25), 0 lint errors, 105 lint
  warnings (19 waived), 0 broken cross-refs (2037 checked).
  Warnings are the accepted baseline, not failures (zero-warning gate
  covers Lean only).

### Stage D surface (added 2026-12-19)

The store/memory/OCap line landed after this packet's construction. Its
trust base, in the same spirit:

- **The Lean store model is the specification.** `evalStore`
  (`Morph/StoreEval.lean`) and its agreement theorems
  (`Morph/Proofs/Memory/Agree.lean`) are proved against the executable
  `Memory.lean` operations — there is no trusted lowering between the
  spec and the model (the D-9 verdict: the executable evaluator is
  authoritative, the `Specs/MemoryModel` text is requirements only).
- **The Rust workspace is differentially tested, not proved.** The
  parser, the Cranelift codegen, the runtime, and the LSP are pinned to
  the Lean oracle by the corpus gates — the pins are the trust anchor,
  not proofs. The reference pipeline (source → store evaluator → CLIF →
  native) is exercised end to end by `tests/codegen/`.
- **A deliberately verified-false demonstration.** The store-frame
  monotonicity claim was *proved false* executably (`fe493e8`:
  `evalWithFuel 1` on a container returns `none`, at 2 it evaluates) —
  the process catches overclaims, and the finding is recorded in
  `docs/BUILD-FIRST-LEDGER.md` rather than papered over.
- **The borrow checker is executable and its soundness is proved**
  (M7, `58655ae`): the transfer function and the
  `Borrows_preserves_WFBorrow2` + bridge + soundness decomposition are
  machine-checked; the checker's *completeness* (accepting all safe
  programs) is not claimed anywhere.
- **Environment assumptions, unchecked at run time**: the differential
  gates compare behaviors, not timings or side channels; the native
  path trusts Cranelift's codegen and the host allocator. No gate
  observes the machine beyond process exit codes and output bytes.

## 4. Known issues handed to the auditor

1. `SPEC_CONTRADICTIONS.md` #11 — resolved loop 111 (see trust base
   above). Retained here so auditors can verify the resolution.
2. Statement `let` takes no type annotation; the elaborator fills a
   placeholder the pretty-printer now drops (loop 90). No user impact;
   recorded for the type-syntax work.
3. `morph doc` shows a statement's first line only (no source spans in the
   AST — documented limitation, `Morph/Frontend/DocComment.lean`).
4. **Container arms of `evalStore`** (post-S9): `let_`/`ifThenElse` are
   proved store-threading arms; `forLoop` remains a D-9 placeholder (the
   catch-all delegates to the pure evaluator — no store threading;
   documented, not hidden). Nested ref semantics inside `forLoop` bodies
   must not be relied on. The `block` arm LANDED (2026-12-23, merged at
   `649ce4e`): it is now a proved store-threading arm (the store
   evaluator's block case and the low-agreement theorem's block case
   are machine-checked; the frame's size-form induction). `forLoop`
   remains the placeholder.
5. **Fuel-boundary behavior**: the store evaluator consumes fuel per
   dispatch level; expressions at their fuel boundary return `none` on
   both the pure and store-threaded sides (verified executably,
   `fe493e8`). The corpus pins encode the boundary.
6. **The Rust parser is best-effort**: its fidelity is
   differential-tested against the corpus, not proved. The external
   comparison (`docs/RATTLE-ANALYSIS.md`) found the same shape in a
   comparable system: an agent audit surfaced dozens of front-end bugs
   against zero miscompilations in its verified backend — for morph, a
   parser bug surfaces as a conformance divergence, not an unsound proof.

## 5. How to reproduce```bash
lake build Morph Morph.Tests  # 0 warnings, 0 errors
lake build morph              # the CLI
unset TMPDIR; python3 -m pytest -q            # 844 passed
python3 scripts/spec_tools/cli/main.py lint spec  # 0 errors, 105 warnings (baseline; 19 waived)
bash scripts/cross-ref-validate.sh             # 2037 pass / 0 fail
bash scripts/regression-snapshot.sh             # metrics + no-regression verdict
cargo build -p morph-codegen                  # morph-clif (stage B item B7)
tests/codegen/check.sh                       # 22/22: corpus accept/reject, Lean only
tests/codegen/native.sh                      # 9/9: Lean value vs native value
```

The Stage B section (§6) is newer than the §2 metric counts: those were re-verified
at loop 125 and do not include the `Clif*` modules (loops 144–153). Re-running
`scripts/regression-snapshot.sh` refreshes them; no claim in §6 depends on the
counts.

Note (G-8): run pytest with a clean `TMPDIR` — `TMPDIR=$PWD/.tmp`
breaks one waiver test (harness artifact, not a product defect).

Entry points for reviewers: `Main.lean` (CLI) → `Morph/Driver.lean`
(pipeline) → `Morph/Frontend/Parser.lean`, `Morph/Executable.lean`,
`Morph/Frontend/HIRLower.lean`, `Morph/Frontend/HIRInterp.lean`;
golden error coverage in `Morph/Tests/Driver.lean`, `Morph/Tests/Typing.lean`.

## 6. Era-2 Stage B: what the Cranelift path claims (added loop 153)

The freeze on Era-2 implementation was lifted by maintainer directive
(`docs/ERA2-UNFREEZE.md`, loop 133), and Stage B is the first thing that landed
under it. Scope, subset and reject list: `docs/STAGEB-SCOPE.md`.

**Proved (B1–B6, pure Lean, 0 `sorry`).**

- The CLIF model (`Morph/ClifTarget.lean`) covers exactly the ten instructions
the encoder emits, each with an agreement lemma against the MIR oracle
(`Morph/ClifLower.lean`, B3), and the simulation is stated as a *trace*
(`Morph/ClifSimulate.lean`, B4): a typed step certificate in, `Clif.run` on the
same values out, transported to `execFunc` via `AgreesOnValues`.
- `clif_correct_program` (`Morph/ClifCorrect.lean`) composes that with
`compile_total` into one conjunction over the same HIR value. It is a
conjunction on purpose: no claim is made that a MIR failure implies a CLIF
failure (the `ERA2-UNFREEZE` safeguard).
- The printer/parser (`Morph/ClifRender.lean`, B5) round-trips at the *token*
level (`parseFunc_toksFunc`, `parseFunc_toksFunc_append`). The text layer is
delegated to `cranelift-reader`.
- The emitter (`Morph/ClifEmit.lean`, B6) is `rfl`-equal to `blockEncode` on the
shape `lowerProgram` produces, minus the unit prologue (CLIF has no unit value).

**Evidence only (B7–B8).** `codegen/` (bin `morph-clif`, package
`morph-codegen`) pins `cranelift-codegen` / `-reader` / `-object` / `-module` /
`-native` at **0.137.1** (newest stable line; `0.138.0-rc.1` is a prerelease and
was not taken). It reads the artifact, compiles it, emits an object, links
against a two-line C runner calling `morph_main`, and `tests/codegen/native.sh`
compares each native program's stdout against the value `morph run` printed:
**9/9 agree**, including a negative value and one above 32 bits.

New trusted components: `cranelift-reader`, `cranelift-codegen`,
`cranelift-object`, `cranelift-module`, `cranelift-native`, the system `cc`, and
the embedded C runner (`codegen/src/main.rs`).

**Precedent worth an auditor's attention.** The printer originally wrote `%v1`
where CLIF spells `v1`, so no artifact was readable; B5's proofs covered the
token stream and had delegated the text to the reader without ever asking it.
Both defects of this stage (that spelling, and a unit-valued program printing an
undefined `v0`) were found by *running the pipeline*, not by proofs, and both are
now pinned by goldens or corpus rows. Mappings that say "delegated to a trusted
component" should be read as "unchecked by us", not "accepted by it".

## 7. Stage C closure, D-7, and the Stage-D memory core (in scope)

Stage C closed after the §6 snapshot: the first-order pipeline
(HIR run → MIR run → CLIF text) is proved end to end, and the one open
item — the CLIF `call` encoder, refused for want of the call ABI
decision (D-7) — is decided and landed. D-7 took option B+C (typed
signatures per the Runtime marshal table, declared Morph-side); the
encoder, its agreement lemmas, and per-shape refusal pins are in the
tree and green (`Morph/Tests/ClifCall.lean`). No surface syntax builds
a multi-function `CallProg` yet, so whole-program emission is proved
over explicitly constructed programs (driver path deferred, stated in
the tree — not a gap in the proof).

The Stage-D memory core is proved and is inside this audit's baseline
by sprint design (the last proof work before the invites):

- **D1.** `HeapSafe` over `Morph/Memory.lean` blocks (allocated ⇒
  in-bounds, freed ⇒ unreadable, no resurrection) in
  `Morph/Memory.lean`, preserved by allocate/free/write in
  `Morph/Proofs/Memory/Safety.lean`. Reads are pure projections, so
  read preservation is vacuous (stated, not faked). One provisional
  default the auditor should attack: `Block.freeBlock` scrubs freed
  bytes to `undef`, which makes `free` preserve safety
  unconditionally. The pre-scrub hole (write-then-free left a defined
  byte observable) is a retained pin; the remaining bypass needs
  direct block-API misuse no `Memory`-level path performs (also
  pinned). If the scrub is rejected, D1 re-proves under checked
  wrappers — a refactor, not a redesign.
- **D2.** The borrow–heap bridge (`Morph/BorrowHeap.lean`): `heapOf`
  projects provenances to a canonical heap (one block per borrowed
  register, block id naming the register), total on the base-place
  fragment, refusing `deref` loans (pinned). The agreement
  `wfBorrow_heapSafe` (`Morph/Proofs/BorrowHeap/Agreement.lean`)
  closes D2. Openly recorded for the audit: stage-1 `WFBorrow` holds
  of every loan list (field-equal loans are value-equal), so the
  agreement rests on the projection's faithfulness, not on the
  premise — stage-2 NLL kill is what makes borrow well-formedness
  real. Of particular audit value: whether the canonical heap is the
  right image (it forgets capabilities and lifetimes), and whether
  any `Memory`-level path builds the pinned bypass states.

D-9 is carried on its provisional default (executable `Memory.lean`
authoritative; `Specs/MemoryModel` cited as requirements only, not
bridged). D-8 (`stepActor` interface) and D3/D4 are explicitly *out* of
this audit's scope — reading only until the review closes, drafting in
S16 (see §8).

## 8. Era-2 scope for auditors to react to

- `docs/ERA2-BACKEND-SCOPE.md` (Stages A–C closed in the tree, Stage D
  scoped in `docs/STAGED-SCOPE.md`, open audit questions) +
  `docs/STAGEA-PREP-125.md` (Year-1 design-only positions:
  strict-subset `morph build` contract, verified-lowering default, MIR
  small-step gap). The Year-1 freeze was lifted by maintainer directive
  (`docs/ERA2-UNFREEZE.md`, loop 133): Stages A–C and the Stage-D
  memory core (§7) landed before this audit and are in scope. What has
  *not* landed — and must not until the review closes — is D3/D4 proof
  work and any change the review contests.

## 9. Hard gate

**Sending review invitations is the hard gate for this sprint and is NOT
done here.** The packet above is the prep; invites (recipients, access,
timeline) require the maintainer. Do not mark Sprint 9 complete on packet
authorship alone.
