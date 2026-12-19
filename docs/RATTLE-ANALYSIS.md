# Rattle analysis: Anthropic's verified systems language

**Verdict first.** Rattle and morph attack complementary halves of the same
problem. Rattle proves the *compiler and its programs* down to x86 bytes —
and trusts the front end that lowers source to MIR. Morph proves the
*language's semantics* itself in Lean — and differentially tests the backend
that lowers it to native code. Rattle's `exprc` demo (its theorem: "when
Linux loads and runs the bytes it emits, they print what the interpreter
returns") is exactly morph's differential corpus gate, but machine-checked
instead of executed. Each project's trusted gap is the other's verified
strength.

Status: research preview, not maintained, not accepting contributions
(Anthropic PBC, Apache-2.0). x86-64 Linux only.

## Architecture

Three artifacts in one repo ([github.com/anthropics/rattle](https://github.com/anthropics/rattle)):

| Artifact | What it is |
|---|---|
| `rattle/` | The language: compiler, program logic, stdlib, examples |
| `antt/` | AnTT — a Cartesian cubical type theory / proof assistant; contracts and proofs live here |
| `x86-model/` | A formal, executable (Lean) model of x86-64 + Linux processes; Linux boots on it |

The proof chain: surface source → MIR (**trusted front end**) → proof
obligations over MIR semantics (machine-checked in AnTT) → verified backend
lowers MIR to x86 (each backend proves it preserves semantics) → theorems
are stated against the x86/Linux model (**tested, not proved, against real
hardware**). Verified `unsafe` is proved in separation logic; the borrow
checker is *not trusted* — AnTT checks its output.

Bootstrapping: AnTT (built by Cargo) runs a small Rattle compiler written in
AnTT, which compiles the real compiler; the compiler then rebuilds itself
through repeated O3 builds, the last two required to match byte for byte.
The final `rattle` executable is *not* verified (it links AnTT + musl), so
the backend's proofs are separately rechecked with AnTT alone.

Scale claims (all self-reported, preliminary): a verified zlib decompressing
~1.5× faster than libdeflate; a verified ray tracer proved from the
rendering equation down to floating point, SIMD and threads; nearly all of
Mathlib as an AnTT library (~230k theorems, ~6 min cold check on 16 cores).

## The contract and proof model

- **Contracts**: `requires` / `ensures` clauses in AnTT, plus `#[total]`,
  `#[never_panics]`, `#[unconfined]`. `x.now` / `x.old` / `x.new` name
  referent states across calls. Contracts see mathematical values: a `u8`
  is a natural number, a `Vec` is a list.
- **Proofs are data**: the compiler generates a record type
  (`needs.max-needs`) with one field per open goal; a proof is a value of
  that record. The build prints every open goal with the facts in scope at
  that program point. `?` holes make unfinished proofs navigable.
- **Obligations replace runtime checks**: every arithmetic operator, index,
  cast and float op carries a proof obligation (no overflow panic, no bounds
  check — the caller proves it). The Rust dialect restores Rust's runtime
  checks and panics, proving safety without contracts.
- **Types**: linear by default, affine with `#[derive(Drop)]`, `Copy` types
  dup via `memcpy`. Ghost fields carry type invariants; `Model` impls give
  the mathematical value contracts see. Lock levels prove deadlock freedom.
- **The proof assistant**: AnTT is explicitly designed for agent-authored
  proofs — predictable (not clever) implicit/instance solvers, tactics with
  no mutable goal state (unlike Lean), controlled unfolding instead of
  opacity hints, declaration-level parallel caching with definitions opaque
  by default. Classical axioms (LEM, choice) are opt-in per crate and
  printed at verification. A slow, separately-verified kernel (via Aeneas;
  proof unpublished) can recheck critical terms.

## The trusted base (from `rattle/docs/THREAT_MODEL.md`)

Trusted: AnTT's kernel + elaborator + cache ("no person has read the kernel
line by line"); the front end (source→MIR and contract parsing); the
definitions (MIR semantics, program logic, theorem statements, stdlib
contracts); the machine model; the driver; the `rattle` executable and its
bootstrap; Bazel + caches + SHA-256. Not trusted: the borrow checker and
the proof generator (AnTT checks their output).

Notable honesty in the threat model:

- **Agent red-teaming found real bugs**: an audit by AI agents found *dozens*
  of front-end bugs, foreign-code bugs and contract bugs — but no
  miscompilations in the verified backend for programs without foreign code.
  Since proofs describe the MIR the front end produced, a miscompiled
  program can still verify.
- **Known holes are exploited and documented**: stale AnTT caches and
  order-dependent custom axioms were used to verify *false contracts*
  (deliberately, as demonstrations). Misleading contracts are listed
  (e.g. `Some LIMIT` in a pattern binds a fresh variable).
- **The machine gap is tested, not proved**: the x86/Linux model boots real
  Linux, GCC, Python, and Lean itself, but its match with real silicon is
  empirical; environment assumptions (no debugger, no `/proc` writes, fds
  0–2 open) are unchecked at runtime.
- **Foreign code voids everything**: each FFI contract becomes an axiom;
  one false axiom destroys every guarantee including memory safety.

## Comparison with morph

| Axis | Rattle | morph |
|---|---|---|
| What is proved | A specific compiler + specific programs, to x86 bytes | The language's semantics (the Lean model is the spec) |
| Proof substrate | AnTT (cubical TT, agent-first, new) | Lean 4 + Mathlib (mature, 0-sorry policy) |
| Object of proofs | MIR (a compiler IR) | The denotational/operational semantics + `evalStore`, borrow soundness (M7), OCap noninterference (M3) |
| Front end | Trusted, known buggy (dozens of agent-found bugs) | Rust parser, differential-tested against the corpus — no source→spec gap to close because the spec *is* the semantics |
| Backend | Verified O3 backend, competitive with LLVM | Cranelift, unverified — pinned by differential gates (50/50 native, 58/58 corpus, 6/6 store) |
| Machine-level end | An executable x86/Linux model (tested vs real) | None — theorems stop at the model; native gates are empirical |
| Memory safety | Polonius-style checker, untrusted-but-checked output; separation logic for unsafe | Executable borrow checker with proved soundness (`Borrows_preserves_WFBorrow2` + bridge + seq soundness) |
| Program verification | The product: users write `requires`/`ensures` + proofs | Not yet a product: morph verifies the language, not user programs |
| Concurrency | Threads, lock levels, async/pin, TSO memory model | Not yet in the verified surface |
| Differential oracle role | The MIR interpreter (fuzzing target for the backend) | The Lean interpreter (byte-for-byte oracle for the native backend) |

The structural insight: **morph's differential gates are Rattle's `exprc`
theorem without the proof**. Morph already has every ingredient Rattle's
exprc demo uses — a reference interpreter as the specification, a compiled
artifact, and a pinned comparison — except the last step is executed per
commit rather than proved once. The Rattle-shaped path for morph's 1.x:
state `native_output(src) = evalStore Semantics(src)` as a theorem by
verifying (a slice of) the compiler against the Lean semantics, exactly as
Rattle's backend is verified against MIR. Rattle's bootstrap backend (the
"simple, verified backend" used for the first self-host stage) is the
template: a *small* verified backend first, the optimizing one later.

Conversely, Rattle's trusted front end is precisely the class of gap morph's
architecture closes for free: in morph the semantics is not a compilation
target but the definition, so there is no "verify the wrong program" hole —
only the parser's fidelity, which the conformance suite measures.

## What morph can adopt

1. **Proof-obligation UX**: Rattle's "the build prints each open goal with
   what is known at that point" is the best-in-class answer to the
   can't-read-proofs problem. Morph's LSP diagnostics can adopt the same
   shape for its Lean proof surface.
2. **A THREAT_MODEL.md**: enumerate morph's trusted base (Lean kernel; the
   Rust backend, runtime, parser; the differential harness) and its known
   holes (the `block`/`forLoop` placeholder semantics is one), following
   Rattle's format of listing exploited demonstrations.
3. **Agent-first proof ergonomics**: AnTT's design rules (no mutable tactic
   state, predictable solvers, declaration-level caching, opaque-by-default)
   are a checklist for morph's own proof-loop ergonomics — morph's
   hosting01 round-trip loop would benefit most from declaration-level
   caching.
4. **The verified-small-backend trajectory**: land a minimal verified
   compiler slice (exprc-shaped) before attempting anything like a verified
   optimizing backend.
5. **Contract surface for user programs** (the 1.x product question): if
   morph ever verifies user programs, Rattle's design — obligations lifted
   to the verified IR, borrow checker discharge automated, tactic + hand
   proof escape hatches, dialect for gradual adoption — is the most complete
   published blueprint.

## Sources

- README: https://github.com/anthropics/rattle
- Threat model: https://github.com/anthropics/rattle/blob/main/rattle/docs/THREAT_MODEL.md
- Language guide: https://github.com/anthropics/rattle/blob/main/rattle/docs/GUIDE.md
- AnTT: https://github.com/anthropics/rattle/blob/main/antt/README.md
- Compiler folder: https://github.com/anthropics/rattle/blob/main/rattle/README.md
