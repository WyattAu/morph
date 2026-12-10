# Morph: the five-year plan (2027-2031)

> Sprint-level execution view. `LONGTERM_ROADMAP.md` stays the horizon view
> (the 10-year North Star); this file is the first five years of it written
> as 20 quarterly sprints with the workflows each sprint runs.
>
> Written 2026-12-10 at `0df6ae6`. Confidence is honest about distance:
> Years 1-2 are planned against the tree that exists; Years 3-5 are
> direction, re-forecast at every annual review.

---

## 0. Where we start (the 2026 baseline)

| Area | State at the plan's start |
|---|---|
| 1.0 | freeze package ready (`docs/FREEZE-1.0.md`); the verified I/O pipeline |
| The verified model | `Memory` authority (ADR-037), `evalStore` (ADR-039), `RefStmts`, per-block rights + cast attenuation (ADR-042), OCap noninterference (ADR-041), stage-2 NLL borrows, actors D3/D4 |
| The store-threaded actor step | `Morph/ActorStore.lean`: the integration's first four slices landed; the D4 witness is the open design item |
| The compiler | Cranelift backend for the I/O subset (print/read/str/concat); references not lowered; parser gaps (paren-comma multi-actual, unary minus); no `match`, no closures in argument position |
| The runtime | Rust: fibers, MPSC queues, work-stealing deques, per-fiber stepping |
| Governance | ADR-driven (036-042 approved 2026-12-09); the ledger records every slice; the gates are non-negotiable |

## 1. The invariants (never traded away)

- **I1 - No theorem's scope silently weakens.** A new slice grows the fragment
  by constructors beside the old ones; an old theorem keeps its statement.
- **I2 - A semantic slice lands with Lean theorems or a byte-for-byte
  differential against the verified interpreter** - or it does not land.
- **I3 - The gates.** Full Lean library exit 0, 0 sorries, native agreement,
  corpus agreement. Every sprint ends green or does not end.
- **I4 - Decisions are ADRs** with dated defaults; silence past a deadline
  ratifies the default, and the ratification is recorded.
- **I5 - The ledger.** `docs/BUILD-FIRST-LEDGER.md` names every landed slice,
  its evidence, and its lesson.

## 2. The cadence

A **sprint is one quarter** (13 weeks); 20 sprints carry the five years.
Every sprint runs the same shape:

| Weeks | Phase | Artifact |
|---|---|---|
| 1-2 | Design | the ADR(s) of the sprint, with the alternatives and the dated default |
| 3-8 | Implementation | the model/compiler/runtime change, with the failing test or the open theorem first |
| 9-11 | Proof and hardening | the Lean proofs or the differential corpus, the full gates |
| 12-13 | Release and handoff | the ledger entry, the release notes, the next sprint's ADR drafts |

A sprint starts from `main` with all gates green and ends with everything
committed and pushed. A sprint that misses its exit criteria is re-scoped,
not extended: unfinished items return to the queue with their exact next
slice written down.

## 3. The workflows (reusable)

### W1 - The semantic slice (the proof loop)

The loop every model-level slice runs; it produced ADR-041/042's landings.

1. Read the target module end-to-end; never write a "new" module before
   checking what already exists (the `BorrowHeap` incident).
2. Write the ADR: the decision, the alternatives, the consequences, the
   dated default.
3. State the theorem with the old scope intact; grow the fragment by
   constructors beside the old ones.
4. Implement the model change; keep every old theorem's name and statement.
5. Prove. The compile-fix loop is bounded: fix tactics, never weaken the
   statement. Stuck means the statement was wrong - go back to step 3 with
   an ADR amendment.
6. Run the full gates: library build, 0 sorries, the CLI build, cargo,
   native, corpus.
7. Update the ledger (slice, evidence, lesson) and the ADR's landing record.
8. Commit and push in one gesture. The dev tree flaps: a written-but-
   uncommitted change can vanish.

### W2 - The compiler feature

1. ADR: the feature, its surface syntax, its typing, its lowering.
2. A differential test first: the program, its expected output, in the
   corpus.
3. Lower in `codegen`; the artifact must agree byte-for-byte with the
   verified interpreter on the corpus.
4. The spec update (`spec/`), and the freeze-impact review: is this inside
   the 1.0 frozen surface? If yes, the freeze list changes by ADR.
5. Gates: native + corpus + the Lean suite.

### W3 - The runtime feature

1. Design note in the runtime crate: the data structure, the invariants,
   the failure modes.
2. Rust tests, including the concurrency stress test.
3. If the feature has a Lean model, update the model in lockstep and prove
   the refinement lemma (the runtime's behavior is an instance of the model).
4. Gates: the workspace build, the runtime tests, the codegen differential.

### W4 - The release

1. Refresh the freeze package's evidence to the release commit.
2. Walk the sign-off checklist; the maintainer signs.
3. Release notes from the ledger; tag; site update.
4. Post-release: the next sprint's ADR drafts.

### W5 - Security and certification

1. Threat model; the audit's scope; the external auditor.
2. The remediation ledger: every finding with its fix and its regression test.
3. The certification evidence pack: the gates' logs, the traceability matrix,
   the tool qualification story.

### W6 - The ecosystem

1. RFC; the spec change; the implementation; the docs; the registry entry.

## 4. The five years

### Year 1 (2027) - "1.0 ships, the 1.x spine"

**S1 (Q1) - 1.0.**

- Goal: the 1.0 release of the verified I/O pipeline.
- Work (W4): the sign-off, the release notes, the conformance suite v1, the
  site, the install story.
- Exit: `FREEZE-1.0.md`'s checklist signed; the tag published.

**S2 (Q2) - the reference lowering and the typed store ABI.**

- Goal: the compiler lowers `refCreate`/`refLoad`/`refStore`/`refFree`/
  `refCast`, which unblocks ADR-042's typed layout.
- Work (W2): the ABI ADR (sizes from `Typ`, alignment, the value encoding,
  the per-block type); the codegen arms; the differential corpus for the
  store programs.
- Work (W1): the model's typed cell replaces the one-byte cell; the
  `valueToByte` pins retire into the typed encoding's roundtrip theorems.
- Exit: the store programs agree natively; the typed ABI ADR accepted.

**S3 (Q3) - the 1.x language spine.**

- Goal: the parser gap, unary minus, `match` at statement level, and the
  stdlib v1 (`len`, slices, string search).
- Work (W2) for each; the corpus grows by a case per feature.
- Work (W1): ADR-038's linear usage types (the send/recv discipline) - the
  first real use of the capability types in the type system.

**S4 (Q4) - the actor runtime on the store.**

- Goal: `stepActorStore` becomes the runtime's step; the store-threaded
  mailbox layer completes (the D4 witness design lands).
- Work (W1) for the witness; (W3) for the runtime's store.
- Release 1.1/1.2 per the ledger.

### Year 2 (2028) - "2.0: the memory and capability release"

**S5 (Q1) - typed ABI end-to-end.** The typed store, the per-block type, and
the OCap enforcement in the compiler and the runtime. Exit: the OCap
noninterference is stated and proved over the typed store.

**S6 (Q2) - the borrow checker in the compiler.** Stage-2 NLL (`WFBorrow2`)
becomes the compiler's checker; the diagnostics; the borrow corpus. Exit:
the checker's acceptance implies the invariant (the checker-soundness
theorem).

**S7 (Q3) - concurrency proofs.** Progress and deadlock freedom for the
actor fragment (the D4 witness completed); the scheduler's fairness
assumptions documented. Exit: `actors_progress` and the deadlock bridge on
the store-threaded step.

**S8 (Q4) - 2.0.** The release, stdlib v2, the package manager MVP
(manifest, lockfile, the local registry).

### Year 3 (2029) - "the toolchain year"

**S9 (Q1) - the developer loop.** LSP (hover, go-to-definition, diagnostics),
the formatter, the debugger, the profiler; incremental compilation.

**S10 (Q2) - the FFI boundary.** The `marshal`/`unmarshal` specs completed
and proved; C interop; the calling-convention model against the actual
Cranelift assignment.

**S11 (Q3) - platforms.** ARM64, macOS, Windows; a WASM target if the backend
supports it; the cross-platform CI.

**S12 (Q4) - 3.0: the effect system.** Capabilities as types (the `refType`
generalized); the effect rows; the release.

### Year 4 (2030) - "the ecosystem year"

**S13 (Q1) - the registry GA.** The public package registry, docs generation,
the stdlib suite.

**S14 (Q2) - certification.** The safety-critical evidence pack; the external
audit; the first certification (the target domain chosen with the pilots).

**S15 (Q3) - the pilots.** Two production pilots in different domains (e.g.,
settlement and embedded), each with a case study and a bug report loop.

**S16 (Q4) - 4.0.** The release; the conformance suite v2.

### Year 5 (2031) - "the verified-stack year"

**S17 (Q1) - compiler correctness.** The semantic-preservation theorem for
the full language (the HIR interpreter refines to the backend).

**S18 (Q2) - the runtime refinement.** The Rust runtime refines the Lean
runtime model (the simulation relation proved).

**S19 (Q3) - the standard.** The language standard published; the conformance
suite; the governance and foundation story.

**S20 (Q4) - 5.0.** The release and the five-year report.

## 5. The metrics

| Axis | Year-5 target |
|---|---|
| Proof | 0 sorries; the full semantic surface machine-checked; the compiler's preservation theorem |
| Language | the conformance suite at 100% for the documented surface; stdlib v3 |
| Ecosystem | the public registry; two production pilots; one certification |
| Trust | the runtime refinement; the published standard |

## 6. The risks and the hedges

- **The compiler reference lowering** (today's binding constraint). Hedge:
  the model stays authoritative (ADR-037); the typed ABI ADR is written and
  dated, so the slice starts the day the lowering exists.
- **The proof-scope drift.** Hedge: I1 + the fragment-grown-by-constructors
  discipline + the ledger.
- **The ecosystem adoption risk.** Hedge: the pilots start in Year 4, not at
  the end; the stdlib and tooling are scheduled before the registry GA.
- **Maintainer bandwidth.** Hedge: the ADR defaults ratify on silence; the
  sprints are re-scoped rather than extended.
