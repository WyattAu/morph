# Morph 1.0 freeze list

- Status: **Proposed freeze, sign-off-ready** (2026-12-05; evidence
  re-verified 2026-12-15 at `e5d2f7a`). Items here are what `1.0`
  guarantees; everything else is explicitly out. The sign-off is the
  maintainer's; the checklist below is the package for it.
- Evidence base: the gates below ran at commit `334fe38`
  (21/21 native, 29/29 corpus, 0 sorry, full Lean suite exit 0);
  re-verified green at `13d1c52` (22/22 native, 30/30 corpus); current
  at `e5d2f7a`: 50/50 native, 58/58 corpus, 8/8 store rows, 58/58
  conformance over 36 features, 0 sorry, full Lean suite exit 0 (the
  Lean suite now builds on hosting01 per the fleet's Lean rule). Every
  landing since is documented in `docs/BUILD-FIRST-LEDGER.md` and
  verified outside the frozen surface, see the out-of-1.0 list.

## The verified core (frozen)

- The HIR→MIR statement lowering is **total** on the call fragment
  (`lowerCallStmts_total`) and its **program-level dispatch agrees
  with the verified HIR interpreter** (`lowerCallProg_correct`) —
  machine-checked, zero `sorry`s, no axioms beyond Lean's kernel.
- The emission lemma chain
  (`hasPrintSentinel_append` → `lowerExpr/lowerBlock/lowerArgs_noSentinel`
  → `lowerCallStmts_noSentinel`): print-free programs lower
  sentinel-free, so the guarded `substPrintCalls` postpass is the
  identity on exactly the programs the theorems scope to.
- Proof scoping preconditions (SPARK-style, stated not discharged —
  each names one lexer/grammar fact):
  - `hnp` (`stmtNoPrint`): the program is print/read/concat-free in
    the executor-agreement scope; those builtins are oracle-only and
    covered by the differential corpus instead.
  - `hnames`: no user function carries a `free:`-prefixed head name
    (source identifiers cannot contain `:`).

## The differential discipline (frozen)

- Every I/O builtin lands only with a byte-for-byte differential
  against the verified interpreter (`morph run` vs the cranelift
  artifact): print int / print bool / print string / read line /
  str / concat. `tests/codegen/native.sh` + `tests/codegen/check.sh`
  are the gates; the harness pins deterministic EOF (`</dev/null`)
  so corpus wants are inputs-independent.

## The accepted surface (frozen for 1.0)

- **Stage B branch fragment**: straight-line statements, `if`,
  single-level `while`; no `match`, no declarations inside loop
  bodies (`docs/STAGEC-SCOPE.md` §3).
- **Stage C call fragment**: statement-level calls to top-level
  functions; callee bodies call-free and straight-line; no user
  function named `main`.
- **Builtins**: `print <int|bool|string>`, `read()`, `str <int>`,
  `concat <string> <string>`. Call syntax is space-separated for
  multi-actual calls (`concat a b`, like `add 2 3`); the paren form
  is legal for zero/one-actual calls (`read()`, `str(42)`). The
  paren-comma multi-actual form landed post-freeze (C3, corpus rows
  `paren2`/`paren3`/`paren_nested`) and enters the frozen surface per
  D-5 (2026-12-19, per `docs/D5-BRIEF.md`'s Group B recommendation).
- **Values**: i64 integers (decimal), booleans (`true`/`false`),
  strings (UTF-8, NUL-terminated at the ABI, runtime-owned buffers,
  `i64` handle registers). Unary minus lowers to `0 - e` in the HIR
  (landed post-freeze as C4; enters the frozen surface per D-5).
- **Runtime ABI** (frozen symbol set): `morph_print_i64`,
  `morph_print_bool` (i8), `morph_print_str`, `morph_read_line`,
  `morph_int_to_string`, `morph_str_concat`. Buffers are
  intentionally leaked — the runtime owns every string it hands out.

## Explicitly out of 1.0

- Actors / concurrency (Stage D — the delivery pump + the send-form
  dispatch + the D4 deadlock bridge + the D5 agreement engine all
  LANDED and verified post-`334fe38`; they stay OUT of the frozen
  surface per this list — the frozen I/O surface is unchanged,
  22/22 native / 30/30 corpus re-verified at every Stage-D landing.
  Stage-D remainder: the typed ABI (blocked on the compiler lowering
  references — no reference representation exists in codegen or the
  runtime, ADR-042) and the actor/store integration it gates, plus
  D6's maintainer sign-off. The memory/borrow/OCap line since: D1
  memory core, D2 projection bridge, stage-2 NLL, the store evaluator,
  the per-block rights record with its access gates, the cast
  attenuation, rights monotonicity, OCap noninterference (contexts
  included) and evaluator-level `HeapSafe` preservation. The store
  evaluator's container arms carried the pre-committed D-5 conditional
  (2026-12-19), now RESOLVED: **the `block` arm landed green
  (2026-12-23, merged at `649ce4e`) before the 0.1.0 tag, so it rides
  in the frozen surface; `forLoop` stays out** —
  the ninth pass proved the arm's architecture at the definitions
  level and localized the remainder to a tactical fix
  (`docs/BUILD-FIRST-LEDGER.md`, the ninth pass + addendum). Lands after
  the freeze, in 1.x).
- `match` (expression and statement forms), float/pointer source
  syntax. Closures in argument position, nested calls in any argument
  position, unary minus, and the paren-comma multi-actual call form all
  LANDED post-freeze (C6, C7, C4, C3) and are pulled into the frozen
  surface per D-5 (2026-12-19): they close parser gaps the freeze list
  itself flagged, with differential coverage re-verified green at every
  landing. `match`, float/pointer syntax stay out.
- stdlib growth beyond the builtin set above: the `len`/slice builtins
  landed post-freeze (C8) and are pulled in per D-5 with the same
  rationale; further slices and stdlib stay out (1.x).

## Sign-off checklist (the D6 package)

The decisions a sign-off needs (the maintainer's), each with its
evidence already in the tree:

- [ ] **The frozen surface is the list above** — the I/O builtin set and
  the call-fragment core theorems. Evidence: the differential gates
  (22/22, 30/30) and the Lean suite (exit 0, 0 sorries) at `13d1c52`.
- [ ] **The out-of-1.0 list is accepted** — actors (Stage D landings
  documented, ADR-033/034/035/036/038), `match`, float/pointer syntax,
  further stdlib growth. (Group B — C3/C4/C6/C7/C8 — was pulled in per
  D-5 on 2026-12-19; see `docs/D5-BRIEF.md`.)
- [ ] **The pilot criteria** — D6's process item: who the 1.0 pilots
  are and what they must run (the conformance harness is
  `tests/codegen`).
- [ ] **The 1.x frontier order** — the recommended track:
  (a) the typed ABI (ADR-042; needs the compiler to lower references)
  and then the actor/store integration it gates,
  (b) ADR-038's linear usage types (the send/recv discipline),
  (c) the parser gap + stdlib growth.
  (ADR-037's store authority is decided and its D1/D2/D5-OCap
  consequences are landed.)
