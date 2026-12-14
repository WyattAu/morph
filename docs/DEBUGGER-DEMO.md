# The Morph debugging surfaces — a worked demo (T3)

Every block below is captured verbatim from the `morph` binary at
`9f79ded` (2026-12-14). The demo debugs one failing program end to end:
a type bug, the AST view, a runtime refusal, quick experiments, and the
pipeline timings. The exit codes are part of the surface — a scripted
session can branch on them.

## 1. The type bug: `morph check` explains it (exit 1)

The C9 diagnostics explainer reports the failing subexpression and the
local reason instead of a bare AST dump:

```console
$ morph check '1 + true'
Type error: operator Morph.Core.Operator.add cannot combine Morph.Core.Typ.intType and Morph.Core.Typ.boolType (Morph.Syntax.Expr.lit (Morph.Core.Value.int 1) and Morph.Syntax.Expr.lit (Morph.Core.Value.bool true))
$ echo $?
1
```

The condition case reads the same way:

```console
$ morph check 'if 5 then 1 else 2'
Type error: the condition must be a bool, but Morph.Syntax.Expr.lit (Morph.Core.Value.int 5) has type Morph.Core.Typ.intType
```

## 2. Seeing the structure: `morph parse` (exit 0)

When an expression computes the "wrong" thing, the AST shows which way
the precedence actually bound:

```console
$ morph parse '1 + 2 * 3'
Morph.Syntax.Expr.binop
  (Morph.Core.Operator.add)
  (Morph.Syntax.Expr.lit (Morph.Core.Value.int 1))
  (Morph.Syntax.Expr.binop
    (Morph.Core.Operator.mul)
    (Morph.Syntax.Expr.lit (Morph.Core.Value.int 2))
    (Morph.Syntax.Expr.lit (Morph.Core.Value.int 3)))
```

`*` binds tighter: the top node is the `add`.

## 3. The runtime refusal: the store evaluator (exit 1)

The store corpus's use-after-free program:

```console
$ cat tests/codegen/corpus/store_freed.hum
let r = refCreate 1 iso int;
refStore r 7 int;
refFree r;
refLoad r
```

The good twin round-trips; the freed read refuses. Both exit codes are
scriptable:

```console
$ morph run --store tests/codegen/corpus/store_roundtrip.hum
42
$ echo $?
0
$ morph run --store tests/codegen/corpus/store_freed.hum
stuck: evaluation got stuck or exhausted its fuel
$ echo $?
1
```

The CLI's refusal message is deliberately generic; the exact refusal
semantics are pinned twice: the store corpus rows
(`tests/codegen/store-native.sh`, 6/6 agree natively) and the Lean pins
(`Morph/Tests/StoreEvalExec.lean` — a freed block's read refuses, an
attenuated write drops the byte, a re-acquisition after attenuating
refuses).

## 4. Quick experiments: `morph repl`

The REPL evaluates expressions through the same pipeline `morph eval`
uses; blank lines are skipped, `:quit` or EOF exits:

```console
$ morph repl
1 + 2 * 3
7

if 2 > 1 then "yes" else "no"
yes
:quit
```

Scope note: the REPL evaluates the *expression* language. The
statement-level builtins (for example `len`) are not expression
builtins, so a `len "hello"` line reports `stuck` — use `morph run` on
a file for the statement surface.

## 5. Where the time goes: `morph profile`

```console
$ morph profile plain.hum
parse: 0 ms
run (parse + eval): 0 ms
eval: 0 ms
value: 42
0
```

Limitation (recorded): the profiler's value readout covers the default
statement path. A store program under `morph run --store` returns its
value, but `profile` on the same file reports `value: stuck` — the
store path is not threaded through the profiler yet.

## 6. Diff hygiene: `morph fmt`

The formatter normalizes spacing without touching semantics (T2's
round-trip gate):

```console
$ morph fmt messy.hum
let x = 5;
print((x * 7));
0
```

(The inner parentheses are preserved — the formatter does not
re-associate.)

## The honest limitations (as of `9f79ded`)

- `morph run --hir` / `morph run --store` are **value-only** paths: a
  program whose body uses `print` reports `stuck` on those paths even
  though the default `morph run` handles it. Debug-value programs
  (expression-tailed files) are the intended surface there.
- The REPL's exit code does not reflect a stuck line (it exits 0);
  `morph check` and `morph run` carry the failure codes.
- The step-through debugger (DAP or the minimal trace) is future work —
  this demo is the current observability surface.
