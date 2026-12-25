# Blood analysis: AnomalyCo's pre-alpha systems language

**Verdict first.** Blood is not Morph's competitor so much as its mirror
image at the opposite end of the trust spectrum. Blood optimizes the
*engineering loop* — self-hosting compiler, content-addressed incremental
store, typed service effects, property/model testing, huge batteries —
and is candid that its ownership checker has gaps, its contracts are
runtime checks, and its crypto/TLS are unaudited. Morph optimizes the
*proof surface* — Lean semantics as the specification, 0-sorry theorems,
byte-for-byte differential gates — and accepts a slow hosting01 round-trip
and an unverified Cranelift backend. Blood's BIR verifier is the closest
analog to Morph's proved pipeline: a certificate-checking verifier inside
the compiler, not a proof assistant. Morph's differential corpus is the
analog of Blood's property/compare testing, except Morph's oracle is the
verified Lean semantics rather than a second implementation.

Status: early pre-alpha, no backward compatibility before 1.0, not for
production crypto/TLS (AnomalyCo, MIT). Latest release checked:
v0.0.22 (2026-12-24); default branch `dev` is ahead of it.

## Architecture

Blood is a self-hosting systems language compiling to native code and
WebAssembly, with the compiler, standard library, first-party packages
(UI, SQL, HTTP, compression, image/audio), tools, and an agent skill
in one repository. The compiler is store-backed: checks and tests reuse
earlier verdicts keyed by content digests, and `blood test` reruns only
tests whose reachable definitions changed.

Key mechanisms, from the primary docs:

- **Ownership without lifetime syntax.** One writer or many readers;
  borrows are stated at call sites (`x`, `mut x`, `move x`); the checker
  tracks view origins and ends loans at last use. No GC, no hidden
  refcounts for `Vec`/`str`; `linear` types must be consumed once;
  `Shared<T>`/`Channel<T>` use atomic RC. `std.Unsafe` is restricted to
  `std`, the compiler, and local packages declaring `ffi`.
- **Typed effects.** `fn f(...) needs { S } fails { E }` declares services
  and failure types; `provide { L }` wires implementations at roots/tests
  and the compiler resolves service calls at compile time. This makes
  filesystem/clock/network dependencies explicit and replaceable in tests
  without mocks or runtime containers.
- **Contracts and refinements.** `requires`/`ensures` are checked while
  the program runs — the security policy says explicitly "they are not
  proofs". Refinement types such as `type Percent = u64 where self <= 100`
  trap on violation, with `.check` for runtime validation.
- **BIR verifier/prover.** `compiler/prove` is a certificate-checking
  verifier over BIR: structural/SSA/type checks, numeric abstract
  interpretation, and ownership checks discharge bounds, overflow,
  division, shift, and related guards. Direct emission requires a
  `VerifiedUnit` token minted only by `verify_direct_unit`. There is no
  `assume` op and no `--unproved` bypass in BIR; the prover stays pure
  Blood with no SMT in prover/CI (external SMT is reserved as an offline
  differential oracle for transfer functions).
- **Testing as a language feature.** Property tests draw from a tape,
  shrink failures to small cases, and print replay tokens; `pkg/verify`
  model-checks finite state machines (`Model<S,A>`, `explore`, `liveness`,
  `conform`, `linearizable`) with verdicts `.Proved/.Bounded/.Sampled/
  .Violated/.Unknown`.
- **Incremental discipline.** Pure tracked queries (`Stage<R>` over
  `Reads`) feed canonically sorted `CacheKey`s; invariants demand full
  256-bit framed/tagged digests, versioned domains, no bespoke caches,
  and one canonical owner per concern.

## Performance claims and their caveats

The headline claims are self-reported and should be read with the
project's own caveats:

- Checking a one-line change in Blood's own ~3.6M-line tree took ~0.2s
  (README claim; warm store assumed).
- The Wasm benchmark reports Blood modules 25–27% smaller after gzip than
  Rust across six workloads, but **speed numbers are omitted until
  re-measured**, Rust uses its stock standard library configuration, and
  the regex row is explicitly asymmetric (excluded from wins). The
  harness itself is unusually honest: pinned fixture checksums, zero
  host imports, checksum verification of every timed sample, ABBA
  interleaving, liveness checks, and distinctness gates.
- Security posture is candid: ownership checker gaps remain, contracts
  are runtime checks, crypto/TLS are unaudited, native code/`allow_ffi`
  is fully trusted, downloaded packages are refused host/native access
  unless granted, and caches from untrusted checkouts should be deleted.

## Comparison with Morph

| Axis | Blood | Morph |
|---|---|---|
| Primary bet | Edit-test latency + batteries + typed effects | Verified semantics + differential truth |
| Proof substrate | In-compiler BIR verifier + abstract interpretation (certificate checking, no SMT in CI) | Lean 4 theorems (0-sorry policy) + executable pins |
| Trusted base | Compiler, runtime, `std`, LLVM, linked native code; ownership checker acknowledged gapped | Lean kernel, Rust parser/codegen/runtime, differential harness; backend differentially pinned, not proved |
| Memory model | Ownership/views/linear types, no lifetime syntax; `std.Unsafe` gated | Executable borrow checker with proved soundness; store evaluator proved against `Memory.lean` |
| Effects/services | `needs`/`fails`/`provide` in signatures; compile-time service resolution | Actors/store internal; no user-program effect product (deliberately refused for 1.x) |
| Contracts | `requires`/`ensures` runtime-checked; refinements trap | No user contracts; theorems are the contracts |
| Testing | Property tests with shrinking/replay, finite model checking, deterministic task runner | Corpus/conformance/native differentials against the Lean oracle; Plausible property tests exist |
| Incrementality | Content-addressed store; affected tests rerun in ~0.2s claim | Import-graph affected-set CI + statement-hash manifest; hosting01 round-trip is the bottleneck |
| Backend | LLVM/native + Wasm; BIR verifier gates direct emission | Cranelift, unverified; proved HIR→MIR→CLIF chain + byte-for-byte native gates |
| Maturity | Pre-alpha 0.0.x, no back-compat, huge surface | 1.0 freeze prepared, workshop inventory closed, audit pending |

The structural insight: **Blood's store is what Morph's proof loop wants
to become**. Morph already has the two ingredients Blood's store is built
from — content hashes (`lean-statement-hash.py`) and an affected-set
computation (`lean-import-graph.py --changed`) — but not the warm,
per-definition verdict cache that makes Blood's loop sub-second. Conversely,
Blood's BIR `VerifiedUnit` token is the shape Morph's proved pipeline
already takes (`compile_total`, `lowerCallProg_correct`): a capability
that only the verifier can mint. The difference is that Morph's tokens are
Lean theorems checked by an independent kernel, while Blood's checker and
compiler share one trusted codebase.

## Transferable items for Morph

1. **Content-addressed verdict caching for the proof loop.** Extend the
   statement-hash manifest into per-module cache keys (source hash +
   toolchain + dependency hashes) so unchanged modules skip re-elaboration
   locally, not just in CI. Blood's cache-key rules are the checklist:
   full digests, framed/tagged fields, versioned domains, no truncation.
2. **Replay tokens for differential failures.** Corpus/conformance/native
   failures already print file + got/want; add a deterministic replay
   line (`bash tests/codegen/check.sh <case>`) to every mismatch so a
   failure is reproducible from the log alone — Blood's `bt1_` tokens are
   the model, and shrinking applies to the store corpus's adversarial rows.
3. **Benchmark honesty gates.** Adopt the Wasm duel's anti-cheat list for
   Morph's future benchmark dashboard: pinned checksums, checksum-verified
   samples, ABBA interleaving, excluded asymmetric rows labeled as such.
4. **"Contracts are not proofs" wording.** Morph's audit packet should
   keep Blood's explicit sentence as a template: differential gates are
   runtime checks against an oracle, valuable but categorically different
   from the Lean theorems.
5. **Canonical-owner discipline for tooling.** Blood's invariants page
   (one owner per concern, no bespoke caches, no duplicated lint regexes)
   maps directly to Morph's vendored scripts: the import-graph and
   statement-hash tools already enforce "re-copy from canon, never edit
   here first".

## What not to adopt

- The batteries-included surface (UI/SQL/HTTP/crypto): Morph's refusal
  discipline (C8 precedent) still governs; Blood's own crypto caveats
  reinforce it.
- Runtime contracts as a user-program product: Blood demonstrates the
  cost/benefit honestly, and Morph's D-5 analysis in `docs/D5-BRIEF.md`
  already refuses it for 1.x.
- A same-codebase verifier as a substitute for Lean: Blood's BIR prover
  is impressive engineering, but its trust base is the compiler itself.
  Morph's independent kernel is the differentiator; keep it.

## Sources

- README: https://github.com/anomalyco/blood/blob/dev/README.md
- Security policy: https://github.com/anomalyco/blood/blob/dev/.github/SECURITY.md
- Invariants: https://github.com/anomalyco/blood/blob/dev/docs/invariants.md
- Compiler workflow: https://github.com/anomalyco/blood/blob/dev/docs/compiler-workflow.md
- Ownership guide: https://github.com/anomalyco/blood/blob/dev/docs/guide/ownership.md
- Effects guide: https://github.com/anomalyco/blood/blob/dev/docs/guide/effects.md
- Testing guide: https://github.com/anomalyco/blood/blob/dev/docs/guide/testing.md
- Perf guide: https://github.com/anomalyco/blood/blob/dev/docs/guide/perf.md
- BIR prover: https://github.com/anomalyco/blood/blob/dev/compiler/prove/README.md
- Wasm benchmark: https://github.com/anomalyco/blood/blob/dev/bench/wasm/README.md
- Latest release: https://github.com/anomalyco/blood/releases/tag/v0.0.22
