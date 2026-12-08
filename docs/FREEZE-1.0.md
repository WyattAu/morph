# Morph 1.0 freeze list

- Status: Proposed freeze (2026-12-05). Items here are what `1.0`
  guarantees; everything else is explicitly out.
- Evidence base: the gates below ran at commit `334fe38`
  (21/21 native, 29/29 corpus, 0 sorry, full Lean suite exit 0);
  re-verified green at `cc76c5e` (22/22 native, 30/30 corpus, 0 sorry,
  full Lean suite exit 0 — the actor-model delivery pump landed outside
  the frozen surface, see the out-of-1.0 list).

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
  is legal for zero/one-actual calls (`read()`, `str(42)`) — the
  paren-comma multi-actual form collects only the first actual
  (parser gap, tracked; do not rely on it).
- **Values**: i64 integers (decimal), booleans (`true`/`false`),
  strings (UTF-8, NUL-terminated at the ABI, runtime-owned buffers,
  `i64` handle registers). Unary minus refuses (`toUnOp neg = none`).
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
  Stage-D remainder: D5's taint-side first-order noninterference
  (the soundness finding recorded in the ledger), D6's maintainer
  sign-off — ADR-033, the invariant memo's
  A/B/C decision is pending; lands after the freeze, in 1.x).
- `match`, closures in argument position, nested calls in any
  argument position, unary minus, float/pointer source syntax.
- The paren-comma multi-actual call form (parser gap — fix lands
  with the 1.x frontend pass).
- stdlib growth beyond the builtin set above (len, slices, …).
