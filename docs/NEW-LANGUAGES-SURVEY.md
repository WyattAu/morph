# The 2026 new-language wave: a survey around Blood and Rattle

**Verdict first.** The wave is real, but it is three overlapping waves, not
one movement. (1) A *systems-safety* wave — Blood, Goose, Rue, Weft, Nova,
Nexium, Pia — attacking Rust's annotation burden, effects opacity, and
compile latency. (2) An *agent-authored* wave — a community catalogue
already tracks **75 projects** designed for LLMs/agents as primary authors,
split into syntactic, verification, and orchestration camps. (3) A
*proof-carrying* wave — Rattle, Pia, Millipede, Thermite, Vera, Verus-style
contract checking — where "verified" ranges from kernel-checked proof
terms to SMT discharge to runtime-contract fallbacks, and the label means
very different things in each case. Morph sits in wave (3)'s ancestry
(Lean semantics as specification) and wave (1)'s tooling problems
(incremental latency), but deliberately not in wave (2)'s product surface.

Method and limits: sources checked 2026-12-25. The agent-authored corpus
is the `agentlanguages.dev` catalogue (75 projects as of 2026-12-21); the
systems corpus is primary-project documentation for the direct tier.
"Find all" is bounded by those sources — several projects below days old,
renamed (Zero), or share names with unrelated predecessors (two Bloods,
two Plangs). Benchmark and safety claims are project-reported unless an
independent check is cited.

## 1. The direct systems/verification tier (primary-sourced)

| Language | Bet | Verification story | Maturity signal |
|---|---|---|---|
| **Blood** (AnomalyCo) | Ownership without lifetime syntax; `needs`/`fails`/`provide` services; content-addressed incremental store | BIR verifier (abstract interpretation) + runtime contracts (explicitly "not proofs"); shrinking property tests, finite model checking | Pre-alpha 0.0.x, self-hosting, ownership gaps admitted |
| **Rattle** (Anthropic) | Rust-like dependently-typed contracts proved to x86 bytes | AnTT kernel-checked proof terms; verified O3 backend; front end trusted | Research preview, unmaintained (see `docs/RATTLE-ANALYSIS.md`) |
| **Pia** | Proving-is-compiling ML-like systems language; interval analysis then Z3, counterexamples on failure | SMT goals per operation/contract; certificates record interfaces (not checkable proofs); trusts Z3/MLIR/LLVM | Early (0.2.0): loops/modules/generics partly designed, Apple-silicon lead |
| **Goose** (W. van Oortmerssen) | No heap at all: compiler-assigned data stacks, scope-exit freeing, references survive growth | Static root/lifetime inference; no `unsafe`; whole-program C emission | New (Aug 2026), ~30k-line C++ compiler written almost entirely by Claude Fable from a human design |
| **Rue** (S. Klabnik + Claude) | Mutable value semantics: `borrow`/`inout` call-site modes, affine by default, no stored references | Ownership checker without lifetimes; spec-coverage-tracked test suite | Early research, Rust-implemented direct machine-code emission, no LLVM |
| **Weft** | Four questions per expression: type, mode, place, effect; group borrowing | Datalog spec + production checker agreement gate; Verus model proofs B1–B5/E1–E5 + link B6; proof-coverage certificates per body (fact generator unproved) | Phase 1 only: checker + reference interpreter, no native compiler yet |
| **Nova** | Algebraic effects in the arrow; optional static contracts; M:N fibers | Default verifier trivial cases, optional Z3 backend, runtime fallback stripped in release | Two alphas (Oracle Rust compiler, Carina self-hosted), Boehm GC today |
| **Zero / zerolang** (Vercel Labs) | Agent-first diagnostics (stable codes, typed repair plans, fix-safety labels), `World` capabilities | Static verifier for agent-written machine bytes (dual decoding, CFG/memory/syscall checks); optional proof mode | Pivoted: current README says "not a programming language" — agents write hex bytes, `zero` checks them |
| **Mighty** | Agent-first systems language: capability-typed tools, taint tracking (prompt injection as compile error), deterministic replay | Effects/capabilities in types; structured diagnostics with auto-fix; Cranelift/LLVM/Wasm | Pre-alpha v0.49, very large claimed test surface |
| **Chelis** | Tensor shapes/precision in types; effects and explicit randomness keys; `grad`/`vmap` as transforms | Tiered prover with honest verdicts (`proven_modulo_real_arithmetic` vs `fuzz_validated`); opaque-type invariants become proof obligations | Released Oct 2026, CPU backend real, GPU experimental, domain libraries alpha |
| **Datara** | Affine ownership without annotations; "Evidence Gate" SSA verifier; Cranelift JIT + LLVM AOT + Wasm | SSA well-formedness verification of optimizer passes (not semantic correctness); capability lattice; signed packages | Marketing-heavy v1.5.x claims; treat performance/"zero UB" language as unverified |
| **Nexium** | Ownership + RC without borrow checker; inferred effects (`allocates`, `blocks`, `panics`, …) checked against negative bounds with witnesses | Effect inference to fixpoint; panic discharge by range/guard proofs; effect lockfile (`nx audit --check`) | Self-hosted from one C file, emits C via `zig cc`, spec v1.0 |
| **Plang** (PikachuHy) | "Two-Line Defense": value semantics + `mut`/`!` at call sites; Perceus RC/FBIP, arenas, frozen regions | 26 Lean core-calculus theorems (0 sorryAx) + GenMC/CBMC bounded checks over production C cores; codegen/LLVM/OS in TCB | Research preprint + LLM-eval (1,752 runs); context tax ~2× tokens reported honestly |
| **Vx** | Machine/topology in the type system: placement, routing, capacity; GPU-safe parallel passes | Contracts discharged by a solver written in Vx, answers checked before use (v0.0.7) | Early research (first commit May 2026), feature-status table is unusually candid |
| **Millipede** | Restricted low-level language embedded in Lean 4 | Contracts/cost bounds/linear types; compiler correctness proved to executable bytes; kernel-checked term↔function equations | Lean-embedded, agent-written under direction — closest in proof substrate to Morph |
| **Thermite** | Mandatory `req`/`ens`/`fx` on every function; assurance ladder L4→L0 | Verus/Z3/Lean routes with per-clause engine+trust recording; counterexamples never downgrade; mutation/vacuity checks on contracts | Experimental Linux stack (Verus+Lean+Z3+seccomp); reconstruction partial by route |
| **jkindrix/blood** | Namesake, unrelated: algebraic effects + generational references + linear types + multiple dispatch + content addressing | 234 Coq proofs over a core calculus (not the compiler); runtime stale-reference detection | One-person research compiler, self-hosting claims (3-generation byte-identical), many logged gaps |

Honorable mentions from the same searches (secondary/catalogue-sourced):
**Weir** (lexically scoped effect-handler capabilities, Lean 4 model of a
checker fragment, deterministic simulation), **Mk** (ownership without
lifetimes, LLVM, replayable failing tests), **Fascon** (bare-metal OS
language, generational arenas, C11 emission), **Jda** (from-scratch
x86-64 assembly bootstrap to self-hosting), **Yugo** (invite-only
pre-alpha), **Sakura** and **Vow** (agent-first contracts; Vow via ESBMC
bounded checking over Cranelift), **Vera** (mandatory contracts, Z3 +
runtime fallback, topical anchor of the catalogue below).

## 2. The agent-authored corpus (75 projects)

`agentlanguages.dev` catalogues languages whose designers explicitly
target LLMs/agents as authors. Its taxonomy is the clearest map of the
wave's disagreements:

- **Syntactic camp (25)** — the problem is representational: JSON ASTs
  with no text form (Edict, X07), token-minimal or single-canonical-form
  surfaces (ilo, Mog, Agentica), unicode/dense encodings (H0, Goth),
  SSA-as-source (Magpie), AST-as-source with content addressing (Tacit),
  and structural edit scopes (Separan).
- **Verification camp (36)** — the problem is semantic: mandatory
  contracts and invariants (intent, Quodlang, Sigil), effect rows on
  arrows (Jacquard, Clank, Calor), Z3/SMT discharge with runtime
  fallbacks (Vera, Astra), Lean/Dafny proof export (Aver, NanoLang's
  193-theorem Coq core), content-addressed definitions (Tacit,
  Jacquard), and proof-carrying providers (Truss publishes replayable
  conformance proofs beside source).
- **Orchestration camp (9)** — the problem is coordination, not syntax:
  deterministic replay and evidence bundles (Boruna, Kujo), durable
  workflow runtimes (Hot, Fabro), capability-gated model calls (Lumen,
  Pel, Quasar), and NL-to-workflow translation (SPL).
- **Adjacent/unclassified (5)** — Marsha and Plumbing (infrastructure
  around agent code), Koru (Zig-superset, honestly "compiled on a single
  computer"), Spec (agent-collective IR proposal), Valea (thin public
  evidence). Many catalogue entries are inactive, archived, or
  thought experiments; the catalogue keeps them labeled rather than
  deleting them.

The catalogue's own caveat matters: inclusion requires explicit
agent-as-author intent. That excludes most of §1 (Blood, Goose, Rue,
Pia, Weft, Nova are human-designed systems languages — several
AI-*implemented*, but not agent-authored by design intent) and explains
why the two corpora barely overlap despite sharing mechanisms.

## 3. The established/newly-stable penumbra

Around the wave sits a second ring of languages that are new, newly
stable, or newly relevant without belonging to either corpus:
**MoonBit** (full toolchain, Wasm/native/JS, production-capable by its
own docs), **Mojo** (Python surface over MLIR/GPU, 1.0 claimed
2026-08), **Gleam** (1.x, BEAM/JS typed services), **Unison**
(content-addressed distributed code, 1.0 claimed 2025-11), **Roc**
(platform-based functional, pre-0.1 nightly), **Carbon** (Google's
C++ successor, experimental nightlies), **Hare** (minimal manual-memory
systems, pre-1.0), and **Zig** (0.x but newly incremental). The
verification establishment — Dafny, F*, Lean, Idris 2, ATS, SPARK,
Liquid Haskell, Why3, and Rust verifiers (Kani, Prusti, Verus, Creusot)
— is the ancestry every project's "verified" claim should be measured
against; Pia's comparison page is the most careful single map of that
terrain.

## 4. Discussion: what actually changed in 2026

**The implementation cost of a compiler collapsed.** Goose's compiler was
written almost entirely by Claude Fable from Wouter van Oortmerssen's
design; Rue was implemented primarily by Claude under Steve Klabnik's
direction (~100k lines in weeks after a pre-AI attempt stalled); several
catalogue projects state they were authored end-to-end by agents. The
bottleneck moved from "can we build it" to "what should it guarantee, and
who checks the checker".

**"No lifetime annotations" is the shared slogan, with three different
mechanisms.** Blood tracks view origins and ends loans at last use;
Goose infers reference roots over data stacks that never move; Rue bans
stored references entirely (call-scoped `inout` loans); Weft tracks
places and invalidation through a Datalog spec; Nova keeps a GC and
spends its novelty budget on effects instead. Same ergonomics headline,
incompatible memory models — benchmark wins in each are mostly
data-layout wins, not compiler cleverness.

**Effects became the signature-level contract surface.** Blood's
`needs`/`provide`, Nova's effects-in-the-arrow, Zero's `World`
capability, Mighty's capability-typed tools (taint-checked LLM data),
Sakura's `[permissions]`, Nexium's inferred effect lockfile, and
Jacquard's runtime authority manifest all make "what may this code do"
part of the type. This is the wave's most transferable idea for Morph's
actor/store work: `@forbid(unsafe)`-style ceilings and effect locks are
cheap, local, and reviewable.

**"Verified" now names a spectrum, and the honest projects say where.**
Kernel-checked proof terms to bytes (Rattle's AnTT, Millipede's Lean
compiler) > SMT discharge with checkable counterexamples (Pia, Vera,
Thermite's reconstructed fragments) > in-compiler certificate checkers
(Blood's BIR verifier, Datara's SSA Evidence Gate) > checker/spec
agreement + model proofs over a calculus (Weft, jkindrix/blood) >
runtime contracts (Blood, Nova fallback) > tests and model checking
(Blood's `verify`, Weft's deterministic interpreter). Datara's README —
"zero undefined behavior verified by SSA invariants" for what is
well-formedness checking — is the cautionary example of vocabulary
inflation; Weft's per-body proof-coverage ratchet and Thermite's
"a counterexample is a failure, never a downgrade" are the standards
Morph's own evidence labels should meet.

**Incrementality became a language feature, not a build option.** Blood's
content-addressed verdict store, Pia's per-goal proof cache keyed by
query (body edits don't invalidate callers), Plang's binary module
interfaces, Jacquard/Tacit's content-addressed definitions, and Unison's
codebase-as-database all treat "what changed" as a semantic question.
Morph's import-graph affected set + statement-hash manifest is the same
idea at coarser grain; the next step (§5) is per-module verdict caching.

**Agent-facing diagnostics converged.** Stable codes, structured JSON,
expected-vs-actual fields, typed repair plans with fix-safety labels
(Zero), JSON-first tool output (Weft `--json`, Chelis MCP, Sakura MCP),
and counterexamples as primary artifacts (Pia, Thermite, Vow) — the
compiler output is now an API, and Morph's roadmap item ("every
refusal/error is a stable machine-parseable value: code + span +
violated predicate") is squarely in this convergence.

## 5. Implications for Morph

1. **Evidence labels per claim.** Adopt Thermite/Chelis-style verdict
   vocabulary in Morph docs and gates: `proved` (Lean kernel), `checked`
   (SMT/verifier), `differential` (corpus/native gates), `runtime`
   (contract/assertion), `trusted` (listed residual). The audit packet
   already enumerates a trust base; per-claim labels make it mechanical.
2. **Per-module verdict cache.** Key Lean/gate results by source hash +
   toolchain + dependency statement hashes (extending
   `lean-statement-manifest.json`), so the hosting01 loop's unchanged
   modules skip re-elaboration — Blood/Pia are the existence proofs.
3. **Replayable failures.** Every differential-gate mismatch should print
   a one-line replay (exact script + case) — the cheap half of Blood's
   `bt1_` tokens and Weft's agreement reports.
4. **Effect ceilings internally.** Nexium's effect-lockfile pattern maps
   onto Morph's actor/store test surface: asserting that a fragment's
   inferred effects match a committed manifest catches capability drift
   in agent-written proof code.
5. **Counterexamples as artifacts.** Pia/Thermite/Vow treat the failing
   input as the deliverable; Morph's `Tests/` pins should keep refuted
   conjectures (the fuel-monotonicity counterexample is the model) with
   their minimal reproducers.
6. **Watch, don't chase.** Zero pivoted from language to machine-code
   toolchain within months; Blood shipped eight patch releases in its
   first two weeks; most catalogue entries are inactive. Morph's
   freeze-first discipline (audit, then 1.0) is the correct counterweight:
   adopt mechanisms (diagnostics shapes, verdict caching, replay lines)
   at gate time, not languages at announcement time.

## Appendix: the 75-project agent-authored catalogue

From `agentlanguages.dev/llms.txt` (2026-12-21). Camps: S = syntactic,
V = verification, O = orchestration, A = adjacent, U = unclassified.

- **Syntactic (25):** Agentica, Axis, B-IR, Canlang, Clank, Codong,
  Edict, Faber Romanus, Gallowglass, Goth, H0, ilo, Laze, ll-lang,
  LLMLang, Lume, Magpie, Mog, NERD, qq, Separan, Sever, Tacit, With, X07.
- **Verification (36):** AICore, AILANG, Astra, Aver, BHC/hx, Calor,
  Codex, Cohesive, Gooo, Hale, Intent, Jacquard, Lion, Lom, LOOM,
  Millipede, Modula-9, MoonBit, Muro, NanoLang, Omega, Pact, Prove,
  Quodlang, Raptor, Rattle, reqlan, SEMAPRAX, Sigil, Sweat, Tersalang,
  Thermite, Truss, Vera, Vow, Zero.
- **Orchestration (9):** Boruna, Fabro, Hot, Kujo, Lumen, Pel, Plasm,
  Quasar, SPL.
- **Adjacent (2):** Marsha, Plumbing. **Unclassified (3):** Koru, Spec,
  Valea.

## 6. Second sweep (2026-12-25): more languages, and what Morph can take

A mechanism-led second pass (capabilities/effects, verified compilers,
bootstrap transparency, deterministic simulation) found another ring
outside both corpora above. Primary-sourced highlights:

| Language/project | Distinct mechanism | Evidence posture |
|---|---|---|
| **Weir** | Lexically scoped effect handlers as capabilities; differential-simulation `explore` (same source, threaded/io_uring/simulated handlers); durable-execution handler with journaled answers | Lean 4 model of a checker fragment (Kernel W) proved sound w.r.t. monitors; rest tested (2,636 accept / 4,362 reject corpus with named rules); holes logged openly; LLM-written under direction |
| **Metaxu** | Algebraic effects + modal borrow axes; interpreter *is* the semantics, every backend differentially tested byte-for-byte (output, errors, float formatting) | Working v1 claimed (~2,000 tests); differential discipline is Morph's own, independently arrived at |
| **Bowfin** | Assurance levels `safe`/`checked`/`verified`; `deny_effects` over the transitive call graph | Verified frontend + bounded MIR interpreter today; experimental native compiler; honestly early |
| **Forma** | Agent-trust prototype: contracts, capability-gated effects, evidence reports that distinguish tests from proofs | `UNKNOWN`/`SKIPPED` never optimistic success; interpreter primary, LLVM boundary experimental |
| **SIGIL** (nxrobins) | Two-ring capabilities, taint lattice + algorithmic constant-time mode, Z3 confined to a guarded fragment by construction | Load-bearing compile certificates binding source→Wasm fingerprints; `docs/CLAIMS.md` as machine-checked authority; attack/CVE corpora; young, unproven in production |
| **weft-lang/weft** | *Namesake alert:* set-theoretic types, handlers, deterministic RC, sealed `Unsafe` ring — unrelated to madmax983's Weft | Self-hosted, byte-identical bootstrap claimed on AArch64; pre-alpha |
| **Cancho / Ferrule / Sailfin / Kaikai / Prism / Flow / Osprey** | Linear authority (Cancho, design-stage); effects+caps+scoped ownership (Ferrule α1); capability capsules, self-hosted, on hiatus (Sailfin); effects+Perceus fibers with self-host fixed point (Kaikai); deterministic-simulation spec with content-addressed core and record/replay (Prism); self-hosted effect lowering (Flow) | Mixed: design papers to working compilers; claims vary widely |
| **Sakura / Vow** | Agent-first signatures (effects, errors, contracts); Sakura proves contracts with Z3/cvc5 cross-check and drops only proved runtime checks; Vow via ESBMC bounded checking over Cranelift | Sakura claims v1.0; Vow self-hosted with honest gap list |
| **Mk / Fascon** | Ownership without lifetimes over LLVM (Mk, with replayable failing tests); bare-metal OS language with generational arenas and C11 emission (Fascon) | Small/young; Fascon explicitly AI-built in ~2 months |
| **Helix / Rail / Ernos / Halis / Nyx / Bit / Lom** | Bootstrap-transparency cluster: raw-binary roots (Helix: 299-byte hex0, diverse double compile, chain ends at PTX with `ptxas` trusted-once), byte-identical self-hosting fixed points (Rail, Ernos, Halis snapshot-chain, Nyx IR-identical, Bit stage2==stage3) | Receipts and residual lists stated plainly (Helix is the standard: "commits to a run, does not prove faithful execution") |
| **Axon / Verity / Pyrosome / VessaCC / ScanR / Brack** | Verified-compiler research: Axon (entire Lean compiler + proofs agent-written; optimizers by *credible compilation* — unproved transforms emit certificates a verified checker validates); Verity (EVM EDSL in Lean, macro elaborator trusted, boundary at Yul); Pyrosome (extensible verified compilation in Coq); VessaCC (Lean CompCert port on typed SSA); ScanR (verified low-level language + CompCert-based compiler) | Papers with mechanized cores and explicitly bounded TCBs — the ancestry Morph's Y3/Y5 certified-build items should cite |

Established effect/platform anchors worth naming because the new wave
reinvents them: **Koka** (v3.2.9, 2026-09: effect rows + handlers +
Perceus), **Effekt**, **OCaml 5** effects, **Ante** and **Hylo**
(ownership + effects / mutable value semantics), **Austral** and
**Vale** (linear types / generational references).

### What Morph can actually gain, ranked

**Adopt now (cheap, proven patterns):**

1. **A claims inventory.** SIGIL's machine-checked `CLAIMS.md` and
   Thermite's per-obligation ladder suggest a `docs/CLAIMS.md` for Morph:
   every public claim mapped to its evidence kind (Lean theorem /
   differential gate / runtime check / trusted), so the audit packet's
   trust base becomes queryable instead of prose.
2. **Replayable gate failures.** Blood's `bt1_` tokens, Weir's coin
   replays, Helix's receipts: every corpus/conformance/native mismatch
   should print the exact one-line replay (script + case + seed).
3. **Verdict vocabulary.** Chelis (`proven_modulo_real_arithmetic` vs
   `fuzz_validated`), Bowfin (`safe`/`checked`/`verified`), Forma
   (`UNKNOWN`/`SKIPPED` never success): label each Morph gate outcome by
   evidence kind in the ledger and release notes.
4. **Checker-agreement differentials.** Weft's `agree` (production
   checker vs Datalog spec) and Metaxu's interpreter-vs-backends pattern
   generalize Morph's gates: add an accept/reject agreement corpus
   between the Rust borrow checker and the Lean soundness model.

**Adopt at 1.x (real work, clear payoff):**

5. **Credible compilation for the Cranelift path.** Axon's split —
   verified core phases, unverified optimizers emitting certificates a
   verified checker validates — is the pragmatic middle rung between
   Morph's current differential-only backend and a fully verified one
   (the Year-3 `--certify` / Year-5 `-O2` items).
6. **Per-module verdict caching.** Blood's content-addressed store and
   Pia's per-goal proof cache, keyed by statement hash + dependency
   hashes: the direct attack on Morph's hosting01 round-trip latency.
7. **Deterministic actor/store simulation.** Weir's `explore` and
   Blood's deterministic task runner applied to Morph's actor fragment:
   seeded interleavings over `stepActor`, replayable traces in the store
   corpus.

**Watch/research only:**

8. **Bootstrap transparency gates** (Helix/Rail/Ernos byte-identical
   fixed points, snapshot-freshness checks) as acceptance criteria for
   Morph's Year-5 self-hosted fragment — not before the audit.
9. **Goose's data-stack allocator** as a runtime experiment for Morph's
   deliberately leaked string buffers: scope-exit bump freeing is a
   memory/perf idea, not a language change, and needs its own measured
   slice.
10. **No-lifetime mechanisms** (Rue `inout`, Goose roots, Blood views):
    ergonomics lessons for Morph's diagnostics and borrow-checker error
    messages; no semantics change.

**Explicit non-gains:** batteries-included surfaces, syntactic-coolness
experiments (most of the syntactic camp), and any same-codebase verifier
presented as a proof substitute — the wave repeatedly demonstrates that
the interesting question is never "verified?" but "checked by what,
trusted by whom".

## Sources

- Catalogue: https://agentlanguages.dev/llms.txt and https://agentlanguages.dev/
- Blood: `docs/BLOOD-ANALYSIS.md` (primary sources listed there)
- Rattle: `docs/RATTLE-ANALYSIS.md`
- Pia: https://pia-lang.dev/comparison/ and https://github.com/pia-language/pia-lang
- Goose: https://github.com/aardappel/goose (README/spec)
- Rue: https://github.com/rue-language/rue (README + ownership tutorial)
- Weft: https://github.com/madmax983/weft (README)
- Nova: https://nv-lang.org/
- Zero/zerolang: https://github.com/vercel-labs/zerolang (README) — note the pivot from language to machine-code toolchain
- Mighty: https://github.com/hassard0/Mighty (README)
- Chelis: https://chelis.ch/blog/launch/
- Datara: https://github.com/datara-lang/datara (README; claims treated as unverified)
- Nexium: https://github.com/Londopy/nexium and https://londo.me/nexium/docs/spec.html
- Plang: https://doi.org/10.5281/zenodo.25239873 (preprint; unrelated PLangHQ/plang exists)
- Vx: https://github.com/vx-lang/Vx and https://vxlang.org/
- Millipede: https://github.com/graydon/millipede (via catalogue + docs)
- Thermite: https://github.com/dollspace-gay/Thermite (README + THERMITE.skill.md)
- jkindrix/blood: https://github.com/jkindrix/blood (README)
- Second sweep: https://github.com/weir-lang/weir (README), https://github.com/anoojpatel/metaxu (README),
  https://github.com/gregkrsak/bowfin, https://github.com/sfw/forma, https://github.com/nxrobins/sigil (README),
  https://github.com/weft-lang/weft, https://github.com/alpibrusl/cancho, https://github.com/karol-broda/ferrule,
  https://github.com/SailfinIO/sailfin, https://github.com/kaikailang-org/kaikai, https://sdiehl.github.io/prism/spec.html,
  https://github.com/icantcodefyi/sakuralang, https://github.com/vow-lang/vow, https://github.com/zerodayokay/Mk-Lang,
  https://github.com/super-clutch/Fascon-, https://github.com/Questeria/helix (README),
  https://arxiv.org/html/2605.01660v2 (Axon), https://veritylabs.dev/papers/verity.pdf,
  https://dl.acm.org/doi/full/10.1145/3763052 (Pyrosome)

