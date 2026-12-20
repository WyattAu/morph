# Build-first ledger (directive: `docs/BUILD-FIRST-DIRECTIVE.md`)

> State of the build-first program. Re-read first after restart/compaction.
> Verify claims against the tree before acting — the dev tree flaps.

## Slice 3 design (resolved, the next session's blueprint) — the delivery-semantics + the refusal-as-stuck integration

The recv's totality design point (scoped in the slice-2 entry) is now
RESOLVED. The design: **the delivery-context + the send-form at the
step level**, both OUTSIDE `evalWithFuel` (the shared evaluator stays
pure; the D-4 refusal style stays runtime-side).

**The step's new shape** (Reading-A compatible):

1. **The delivery phase (recv)**: if the scheduled actor's mailbox is
   nonempty, the head is delivered into the evaluation context (the
   free-var binding — the state expression references the message via
   the delivered binding), and the mailbox becomes the tail.
2. **The evaluation phase**: the state expression evaluates in the
   (possibly delivered) context — the fragment members stay total
   (`actorStmts_eval_some` holds verbatim for the v1 constructors; the
   delivered-binding does not affect the totality).
3. **The send-form (the next growth slice)**: the state expression's
   send-form (`.app (.fvar "send") [targetE, msgE]`, the print/read
   head-pattern) is handled at the step level BEFORE the plain
   evaluation: `targetE`/`msgE` evaluate (fragment members), then
   `trySend` performs the gated append. **A refused send (the target
   at capacity) = the stuck outcome** — contained
   (`stepActor_stuck_system_unchanged` restated: the stuck step's
   system is the POST-delivery system — the scheduled actor's mailbox
   is the delivery-consumed tail, every other actor's verbatim),
   witnessed (`actors_progress` verbatim), and boundedness-preserving
   (the refusal is the gate working).

**The containment restatement plan** (the D3 theorems' only breakage):
the delivery phase consumes the scheduled actor's mailbox head BEFORE
the evaluation, so the stuck-step's system is no longer the input
verbatim — the restated containment: the stuck step's system agrees
with the input except the scheduled actor's mailbox, which is the
delivery-consumed tail. `stepActor_stuck_system_unchanged` weakens to
`stepActor_stuck_system_delivery_only`; the witnessed progress and
the fragment totality restatements are mechanical.

**The fragment growth**: `ActorStmts.recvF` (the delivered-binding
reference — totality-preserving) and `ActorStmts.sendF target msg`
(the send-form — the capacity-gated, the refusal-as-stuck) join the
v1 constructors beside them; `MailboxBounded` preservation restates
over the extended fragment (the delivery shrinks ✓, the gated send
respects ✓).

**Cost estimate**: 1–2 focused sessions (the step's structure change
ripples through containment/witness/progress/preservations — all
restatements mechanical, the delivery's mailbox-tail the only new
substantive reasoning).

## Landed: mailbox-lookup preservation, the strong form (5e36e92, 2026-12-06)

- **`find?_set_mailbox`**: replacing the occupant at position i with
  an actor carrying the same id and the same mailbox leaves every
  per-id mailbox lookup unchanged — the find-scan's decisions are
  driven by the ids, and the id at position i is unchanged, so the
  found position is unchanged and its mailbox is the replacement's,
  which equals the original occupant's. Proof: list induction; the
  succ-head case closes via the cons-head's membership (the element
  equals the cons head, trivially in the list); the succ-tail case
  re-derives the tail's length via `List.length_set`.
- **`stepActor_preserves_mailbox_lookup`**: stepping the system leaves
  every per-id mailbox lookup identical — the strong form of
  `stepActor_preserves_mailboxes`: D4's arguments can look mailboxes
  up by id directly.

**Flap incident**: the dev-tree's ActorProgress.lean was
btrfs-flap-reverted to the a87fa5b state mid-session (the
lookup-preservation's-theorems vanished from the working tree); the
tmpfs copy survived and was re-synced. Rule reaffirmed: the dev-tree's
files flapped-REVERT — re-verify the content after every sync, not
just the checksum at sync time.

**Gates**: full Lean suite exit 0 (560 jobs), 0 sorries, 22/22
native, 30/30 corpus.

## Landed: ADR-035 + the capacity model + slice 1's mailbox preservation (e6b156a/7ba2fb8/6aa6b31, 2026-12-06)

The D4-adjacent boundedness: **ADR-035 accepted** — the capacity gate
with the refusal-as-stuck discipline. The decision, the options'
dispositions (B pairing rejected as session-types-fragile; C growth-rate
counting the fallback; linear usage types the 1.x+ frontier — static
bounds without refusal), and the model contract (a refused send loses
the message, documented) recorded in
`.specs/02_adrs/ADR-035-mailbox-capacity-gate.md`.

Landed slices:
- **Layer 0** (6aa6b31): `stepActor_preserves_mailboxes` — over the
  current model, steps never grow/shrink/reorder any mailbox; every
  actor in a stepped system carries the id and the mailbox of some
  input actor. Plus `mem_set_eq_or_mem` (the set-membership
  decomposition).
- **Slice 2** (7ba2fb8): the capacity model — `Actor.cap` (the
  per-actor declared capacity), `spawn`'s capacity parameter,
  `trySend` (the ONLY mailbox growth-point: the target missing or at
  capacity → none, the system unchanged; a refused send loses the
  message — documented), `MailboxBounded` (the invariant),
  `stepActor_preserves_bounded` (the step preserves the invariant —
  the twin of `WFActors` preservation).

**Slice 3 (the next session's focused work):** the
`ActorStmts.send`/`ActorStmts.recv` constructors + the step-level
integration (the state expression's send-form performs `trySend`; a
refused send = the stuck outcome — D3 covers it verbatim). **The
design point to resolve first:** the recv's totality — a recv on an
empty mailbox fails, so the fragment-t totality claim
(`actorStmts_eval_some`) must weaken for the recv constructor (either
a mailbox-availability side-condition on the fragment, or the
totality claim scoped to non-recv members with recv handled at the
step level). The `MailboxBounded`-preservation restatement over the
extended fragment follows.

**Tactic lessons (the mailbox-preservation slice):** `rcases`' `rfl`
pattern on `List.Mem` fails when both the parameter and the head are
non-vars — convert membership to equality first
(`simp only [List.mem_cons] at h` then `rcases h with hEq | h'; subst
hEq`). The `by`-block's tactics must share ONE column (the first
tactic's column sets the block; a mismatched column = "expected '{' or
indented tactic sequence"). `rw [hget]` on a getElem-term with a
DIFFERENT proof-arg unifies fine (proof-irrelevance applies at
isDefEq). And the mem_set_eq_or_mem's succ-head case: `a = x` (the
cons head) closes via the SECOND disjunct — the element is trivially
in the list — not the first (which needs a = b, the new occupant).

## Landed: WFActors preservation — the ADR-034 candidate pin (7b6a03f, 2026-12-06)

Stage D's D3 is now COMPLETE: the invariant decided (ADR-034),
containment + witnessed progress proved (S16 pulled forward), the
`ActorStmts` fragment landed (55e7d63), and **`WFActors` preservation
proved** — `stepActor_preserves_WFActors`: a step (stuck or stepped)
leaves the id map unduplicated; `WFActors` carries over the
scheduler's round-robin unchanged — the hypothesis D4's round-robin
argument chains on.

Supporting lemma: `ids_map_set_eq` — the actor-id map is invariant
under `List.set` at a position whose old occupant carries the same id
(list induction; the cons-cases fire `set_cons_zero`/`set_cons_succ`
+ `map_cons` directly — NO getElem-notation rewrites, which break on
the dependent proof-terms inside `[i]'h`-notation).

**Tactic lessons (this slice):** the `cases h : e with` equation-
generalization proved UNRELIABLE on unfold-shaped goals (the goal's
match-scrutinee stayed unsubstituted — silently); the deterministic
replacement is the `split` tactic (in-place match destruction) with
`rename_i` for the pattern vars and the scrutinee equations. Also:
`rcases Nat.decEq i j`-style Decidable-destructuring fights the ite's
instance — `by_cases` + `subst` + `simp [hne]` is the clean path.
Also: `reduceCtorEq` is no longer in the default simp set — concrete-
ctor equalities need injection+decide or the ctor-inj lemmas.

**The Stage D remainder:**
- D4: mailbox boundedness is STATEABLE over `ActorStmts` — its
  rigorous form needs the **send/recv discipline design** (the next
  decision ask, not yet drafted — what the actor fragment's
  send/recv constructors look like and their per-step budget).
- D5: taint noninterference + OCap (hardest, explicitly last).
- D6: the 1.0 freeze process (docs/FREEZE-1.0.md drafted; D-5 list
  + pilot criteria + conformance-harness growth remain).

## Landed: the ActorStmts fragment — the S16 remainder (55e7d63, 2026-12-06)

Stage D's S16 slot is closed: `Morph/ActorProgress.lean` now carries

- **`ActorStmts`** — the actor-state fragment predicate (v1:
  literals, lambdas — closures are values — the `none` value, and
  blocks of fragment members; grows by new constructors beside the
  old ones per the D-4 contract).
- **`ActorStmtsFuel`** — the computable per-expression fuel bound
  (literals/closures/none cost one step; a block costs one step past
  its members' costs, the foldr bound). The runner reads it directly.
- **`actorStmts_eval_some`** — fragment totality: a member evaluates
  under any fuel at least its cost. The property D4-adjacent
  mailbox-boundedness consumes.
- **`stepActor_stepped_of_fragment`** — the strengthened
  `actors_progress`: a fragment system never steps to `.stuck`
  (ADR-034's restatement over the fragment).
- Pins: literal/lambda/block membership and evaluation at the
  computed bound; the free-variable counterexample (not in the
  fragment — sticks, witnessed).

**Session lessons (Lean):**
- `rcases` on `List.Mem` with an `rfl` alternative substitutes the
  parameter when free; `simp only [List.mem_cons]` flattens a
  two-cons membership into a THREE-leaf Or — the rcases pattern
  needs three leaves (`rfl | rfl | h`).
- `cases` on `List.Mem` does NOT substitute a free parameter in the
  head case (the parameter is fixed, the index unifies) — convert
  membership to equality first (`simp only [List.mem_cons] at he`).
- An `induction` on a predicate whose motive quantifies fuel needs
  the fuel ∃/∀ INSIDE the motive — otherwise the IH's fuel is one
  level off (the block arm consumes fuel at the elements' bound).
- Duplicated anonymous `example`s are legal but a forward reference
  to a later `private def` is not — pin order matters.
- WFF-compiled defs (`ActorStmtsFuel`'s foldr recursion) do not
  iota-reduce for `rfl` — use the equation lemmas via
  `simp [ActorStmtsFuel]`.

**The Stage D remainder:** D4's bridge (mailbox boundedness is now
STATEABLE over `ActorStmts` — its send/recv discipline design is the
next decision ask), D5 taint/OCap, D6 freeze process. The `WFActors`
preservation pin remains a candidate once a state-changing step lands.

## Landed: the len builtin — string byte length (3cdc41d, 2026-12-05)

The stdlib core's third slice: an unbound one-actual `len s` lowers to
`morph_str_len` (the NUL-terminated byte count), result `intType`.
`builtinArgTyp` now dispatches the one-actual gates (str takes an
int, len takes a string) instead of the hardcoded intType check.
Semantics frozen as BYTES (`s.utf8ByteSize` in the interpreter, the
byte walk in the runtime) — matching the string ABI; the corpus's
ASCII rows agree with char counts.

The builtin-row checklist held again — the only NEW friction: the
Or-list witnesses shift POSITION per row (builtinCall_some's
`Or.inr`-nesting) and `ClifEmit`'s accessor paths gain one `.left`
per row; `allI64` is now a 7-conjunct chain. Also: the runtime
staticlib needs a `touch src/ffi.rs` forced rebuild after ffi edits —
cargo's mtime check missed the change once (the flap), and the
missing symbol surfaced as `undefined reference` at cc time.

**Status of the stdlib core:** print (int/bool/str), read, str,
concat, len — the string surface is complete for 1.0. Remaining
stdlib candidates (post-1.0): int arithmetic helpers, `substr`,
comparison-to-bool bridges.

## Landed
: the concat builtin — string concatenation (334fe38, 2026-12-05)

The stdlib core's second slice: an unbound two-actual `concat a b`
lowers to `morph_str_concat` (two NUL-terminated inputs, fresh
runtime-owned result). The builtin-row checklist applied verbatim —
the sixth disjunct in `builtinCall_some` raised its arity bound to
`args.length ≤ 2` (the one-actual arms reprove `1 ≤ 2` via
`Nat.le_succ_of_le`; `callResolved`'s bound followed), `allI64`'s
chain grew a sixth conjunct (the consumers' accessor paths shift one
`.left` per row). `stmtNoPrint`'s varDecl arm is now a three-way
conjunction; `hnp_vd.2.2` is the concat exclusion (the And is
left-associative).

**Discoveries:**
- The call syntax is SPACE-SEPARATED for multi-actuals (`concat a b`,
  like `add 2 3`); the paren-comma form `concat(a, b)` parses as ONE
  actual (parseAppArgs stops at the comma) — a parser gap, recorded
  in `docs/FREEZE-1.0.md` and out of 1.0. Zero/one-actual paren forms
  (`read()`, `str(42)`) are legal.
- The harness pins deterministic EOF, so concat.hum's read-row want
  is the EOF shape (`concat "" b`); the stdin-fed behavior was
  verified manually (both paths print `42 99` on `42 9\n` input).
- morph-clif compiles+links; the PROGRAM output comes from the
  linked `-native` binary — an empty-stdout compile-only run is not a
  failure.

## Landed: the 1.0 freeze list (2811713, 2026-12-05)

`docs/FREEZE-1.0.md`: the verified core, the differential
discipline, the accepted surface (both fragments, six frozen runtime
symbols, the space-separated call grammar), and the explicit outs
(actors → 1.x pending ADR-033's decision; match, nested calls,
unary minus, the paren-comma gap).

## Landed
: the str builtin — int→string conversion (e7082b3, 2026-12-05)

The stdlib core's first slice: an unbound one-actual `str(x)` lowers to
the `morph_int_to_string` runtime call (decimal render, NUL-terminated,
runtime-owned buffer — the same ownership as `morph_read_line`'s line),
typed `stringType` through `builtinResultTys`, gated to int actuals in
`inferBody`/`substPrintCalls` (mixed print+str programs pass through
substPrintCalls's new one-actual arm), encoded via `builtinCall`'s
fifth row, and evaluated in the Core interpreter by `strStep` (the
varDecl arm tries `readStep` → `strStep` → plain eval;
`strStep_none_of_firstOrder` mirrors the read analog in HIRInterp).

**The builtin-row checklist** (every future runtime builtin must touch
ALL of these — the ClifLower row alone surfaced five downstream
Or-lists and the allI64 gate):

1. `HIRFunc`: the `*Head` def, the `builtinResultTys` row, the
   varDecl-app arm's if, the `inferBody`/`substPrintCalls` pass-through
   arms (arity + actual-type gate).
2. `ClifLower`: the `builtinCall` row; `builtinCall_some`'s disjunct +
   its `by_cases` chain; the four other Or-lists
   (`instrEncode_call`'s hypothesis, `callResolved`,
   `instrEncodes_some_noCall`, `instrEncodes_of_hasCall`);
   `ClifCfgEncode`'s two hypothesis lists; `ClifEmit`'s `allI64` `!=`
   chain + its consumers' accessor paths.
3. `Interp`: the `*Step` def + the varDecl arm + the HIRInterp
   `*_none_of_firstOrder` analog.
4. Proofs: the `stmtNoPrint` arm + the varDecl-app none-arm discharges
   (one extra `if_neg` per new arm).
5. runtime ffi + codegen `RUNTIME_BUILTINS` + the corpus row.

**Fragment notes:** `str(-7)` refuses — the unary-minus gate
(`toUnOp neg = none`, the `unary_minus.hum` reject) — v1 corpus uses
positive literals only; nested `str(str(9))` refuses (calls in
argument position are refused — `lowerExpr`'s app arm), and the
interpreter's `strStep` evaluates the arg once, flat.

**check.sh's run pin**: `morph run` inside check.sh's manifest loop
needed `</dev/null` — read.hum consumed the manifest rows after it
(read.hum was last pre-str, so the gap stayed invisible until str
landed after it). Also: the manifest's want column encodes newlines as
literal `\n` (check.sh `%b`-decodes) and must include the final
value's line.

## Landed

| Item | Status | Evidence |
|---|---|---|
| Boolean corpus bug (morph-clif i8 returns) | ✅ fixed, pushed `585a5f6` | `native.sh` 14/14, `check.sh` 22/22 |
| Build-first directive recorded | ✅ pushed `4ec6fbe` | `docs/BUILD-FIRST-DIRECTIVE.md`; HARD-GATES G-3 re-stamped (deferred, review at first launch) |
| Stage D groundwork | ✅ pushed `f4da26f`/`eba1d95`/`b072a8d` | ADR-033; `Morph/ActorProgress.lean` (`actors_progress`, containment); `docs/STAGE-D3-INVARIANT-MEMO.md` (A/B/C decision ask, deadline 2026-12-18) |
| Call-fragment extraction (`toCallProg`) + Driver call stage | ✅ compiles, tree green, **NOT committed** | `Morph/HIRFunc.lean` (`toCallProg`), `Morph/Driver.lean` (buildClif call stage → `Morph.Codegen.emitProg`) |

## Landed: callee return-type inference + multi-function emission (7608fd9)

`lowerFunc`/`lowerCallProg` compute declared return types from the body
(`inferBody`: marshal-table typing over the MIR instructions — `const`
via `Morph.Clif.valueTyp`, `binop`/`unop` carry their own `τ`, `copy`
propagates, `call` resolves through the callee table, everything else
refuses; identity functions are untypable and refuse, documented per the
D-4 contract). `lowerFunc_inv` exposes `τ` + the inference equation;
`Correct.lean`'s consumers (name lemma, destructure at :1465,
`lowerCallProg_correct`'s program shape) updated; evidence pins use
`.intType` returns. The call fragment now lowers to a multi-function
`MIR.Program` that emits whole via `Morph.Codegen.emitProg` (D-7 option C
slice D2): preamble + main + callees + `call` instructions.

**Still open (the next loop):** the Rust `morph-clif` driver compiles
single-function modules only — the emitted multi-function artifact has a
duplicate `%main` signature-declaration line (the D-7 preamble declares
every function including the entry — the reader treats sig-only lines as
imports, so import+definition of `%main` reads as a redefinition) and a
missing declaration for callees whose parameter types are `.unitType`
placeholders (the marshal filter drops their sig). The driver side needs:
multi-function compilation, `main` exported as `morph_main`, callees as
local linkages; the Lean side needs: param-typed signatures for callees
(the param types come from call sites — `inferBody` over the caller with
the callee table gives the actuals' types), entry excluded from the
preamble. Plus a calls corpus case (`native.sh` → 15/15).

**Discovered blocker (the real next loop).** `lowerFunc`/`lowerCallProg`
hardcode `.unitType` return types, and a proper fix is a small **MIR-side
type inference**, not a tail edit:

- `Morph.Clif.bodyResultTyp` computes over **CLIF** instructions; the
  lowering produces **MIR** instructions (`const`/`binop`/`unop`/`copy`) —
  different types, no direct reuse (first attempted, reverted).
- Required: `bodyTypeOf : List (ValId × Typ) → List Instr → Reg → Option Typ`
  over MIR instructions — `const` via `Morph.Clif.valueTyp` (the marshal
  table), `binop`/`unop` carry their own `τ`, `copy` propagates, other
  instructions refuse. Return type = the final register's type; also needed
  for the synthetic `main`.
- **Param types** are the harder half: `fn x -> x` (identity) is untypable
  from the body — param types must come from **use sites** (operator-required
  operand types) or from call sites (all sites must agree). Identity
  functions stay refused in v1; document it.
- Then the proof churn: `Morph/Proofs/Call/Correct.lean` (2,350 lines) cases
  on `lowerCallProg`'s output — the `.unitType` literals become computed
  `τ`s. Then `morph-clif` multi-function support, then the corpus case.

Interim behavior: call programs build to the call lowering and are refused
at emission with the sharpened message — honest, not silent.

## Landed: CLIF function parameters + the multi-function driver (2ebebf1..51e044d)

The item-1 loop landed in three slices, all differential-tested:

- **2ebebf1** — the model: `Morph.Clif.Func` gains `params : List (Reg × Typ)`;
  `blockEncode` threads a params argument into the emitted header
  (`blockEncode_params`: the header declares exactly the caller's list);
  `emitFunc` passes the lowered MIR function's params through;
  `toksFunc`/`parseFunc`/`parseParamPairs` round-trip them (proved);
  `blockEncode_return` generalized over the params argument, `clif_correct`
  recovers `params = []` via `blockEncode_params`.
- **1c08d48** — the dialect: artifacts render in the form
  `cranelift-reader` 0.137 actually parses (checked empirically against the
  reader): headers name parameter *types* (`(i64, i64)`), the entry block
  binds value registers (`block0(v1: i64, v2: i64):`), call-bearing bodies
  carry per-function `sig0 = (…) -> …` / `fn0 = %callee sig0` declarations
  and the call line uses the numeric form (`call fn0(v0, v1)`).
  `abiName` strips HIRLower's internal `free:` prefix at the rendering
  boundary only — MIR keeps the raw name, so the Correct.lean call-fragment
  proofs are untouched.
- **51e044d** — the driver: `morph-clif` filters the ABI documentation lines
  (the reader's grammar has no decl-only form), rewrites symbolic fn
  references to the relocatable user-name encoding (`fn0 = u0:<FuncId>
  sig0` — testcase targets panic in cranelift-module's relocation path;
  FuncId == file position over definitions only), declares everything
  before defining anything (`%main` exports as `morph_main`; callees stay
  `Linkage::Local`), and refuses a parameter-taking `%main` (the runner
  calls it with none).

Result: `tests/codegen/native.sh` → **15/15** (new `calls_add.hum`:
`let add = fn a b -> a + b; let r = add 2 3; r`), `tests/codegen/check.sh`
→ **23/23** rejection goldens hold, Morph + Morph.Tests green, 0 sorry.

Known sharp edges (follow-ups, none blocking):

- `u0:<FuncId>` encodes declaration order; the driver derives it from file
  positions. A future artifact that lets callees reference each other keeps
  working (same mapping) but multi-level call chains are still refused by
  the fragment (`callee bodies call-free`).
- The ld warnings (`DT_TEXTREL in a PIE`) are cosmetic for the current
  runner shape; a `-no-pie` link or `Linkage::Export` on callees would
  silence them if they ever matter.
- Identity functions (`fn x -> x`) still refuse (typed surface parameters
  would lift it); the v1 int-actuals contract stands.

## Landed: the print runtime — driver imports + native linking (ef8822c)

Item 2's first milestone (real I/O): the runtime crate gains a C-ABI
surface (`runtime/src/ffi.rs`) — `morph_print_i64` / `morph_print_bool`
print exactly what `morph run` renders — built as a staticlib that
`morph-clif` links (`MORPH_RUNTIME_LIB`; native.sh builds it on demand).
The driver declares the builtins as imports ahead of the program's own
functions and rewrites symbolic `fn` references to their user-name
encoding. Verified end to end against a hand-written artifact: prints
interleave in program order, the runner prints the final value after.

~~Deliberately deferred~~ **LANDED 2026-12-01 (dff6f8d)**: the `print`
statement lowers, prints natively, and the corpus differential passes
(native.sh 16/16, check.sh 24/24 — both harnesses decode the
escaped-newline wants). The item-2 remainder below is the historical
resume-scope; item 2's next steps are the remaining ABI rows (strings,
pointers) and the runtime's fuller I/O surface. The original
resume-scope (for the record):

1. **Oracle side** (`Morph/Interp.lean`): a `printStep` helper (an
   unbound `.app (.fvar "print") [arg]`, `withPrint` appending the
   rendered line to a hidden `_morph_prints` binding in the statement
   environment) + the `exprStmt` arm branching on it, and
   `Driver.runProgram` lifting the log ahead of the program's value.
   `renderValue` moves to `Interp` (the driver delegates). No agreement
   churn: `FirstOrder` has no `.app` constructor, so `agreeBoth`'s scope
   already excludes print statements
   (`printStep_none_of_firstOrder` proves the discharge by `cases`+
   `nomatch` alone).
2. **Build-lowering** (`Morph/HIRFunc.lean`): `printBuiltin`/`printHead`
   defs, the `inferBody` builtin gate (one int argument, unit result,
   the argument's computed type checked — print of anything unslotted
   refuses), and the `lowerCallStmts` print branch.
3. **The blocker — the call-fragment preservation** (`Proofs/Call/
   Correct.lean` `lowerCallStmts_total`): print statements lower
   SUCCESSFULLY (the runtime call), but their value-flow diverges (the
   surface's exprStmt flow becomes the print-call's result; the MIR's
   `lastVal` stays) — the theorem needs a print-freedom hypothesis
   (`stmtNoPrint` on the statement: not `.exprStmt (.app (.fvar
   "free:print") [_])`) + the exprStmt case discharging the print-shape
   from it (`rw [eq_2]; split at h ×2; the discharge via hnp_s`), and
   `runHIRStmts`'s stuck-derivation for the eval-none case (the unbound
   `free:print` head's lookup fails). Equation numbering is UNCHANGED
   (the print arm replaces the refusal arm — `eq_2..eq_7` stay).
4. **The name reservation**: a user-declared `print` function is
   indistinguishable from the builtin at the HIR-name level
   (`free:print`); the differential corpus excludes user-print programs
   and the reservation is documented (ideally refused at typecheck
   later).
5. **The MIR executor** needs no change for the preservation (print
   stmts are hnp-excluded → vacuous); the executor's builtin arm (the
   no-op-bind) only matters if the pipeline ever executes print-MIR.

## Landed: print-bool end to end (2026-12-03)

`print` of booleans is live on every path: `morph run` renders true/false,
`morph build` lowers `print (1 < 2)` to a native binary via
`morph_print_bool`, and the differential is 17/17 native, 25/25 corpus,
0 sorry.

The lowering shape (differs from the 2026-12-01 recipe in one structural
way — the type does not thread through `lowerCallStmts` at all):

1. HIRFunc: `printBuiltinInt`/`printBuiltinBool` + `printBuiltinArg`
   (name → expected arg type) + `printBuiltinArgOf` (arg type → name);
   the `inferBody` builtin gate dispatches by the computed type against
   the row. `lowerCallStmts`'s print arm stays TYPE-FREE: it emits the
   call under the HIR head itself as a SENTINEL name (`free:print` — no
   user function can carry it, no callee row resolves it).
2. `substPrintCalls rets τenv` (HIRFunc): a MIR postpass in
   `lowerCallProg` that rewrites each sentinel to the typed builtin —
   the register-type environment threads exactly as `inferBody`
   threads it (same arms, same refusals), so variable actuals type via
   the threaded env and inline exprs via their instructions. The
   `inferBody` gate then validates the REWRITTEN body.
3. `hasPrintSentinel` guards the postpass: sentinel-free bodies take the
   `some is` identity path (definitionally), so `lowerCallProg_correct`
   survives with ONE added hypothesis — `hnosent` (the lowered body has
   no sentinel), discharged today by scope: `stmtNoPrint` already
   excluded print statements from the proven fragment, and the
   differential corpus covers them. FOLLOW-UP: the emission lemma
   (`lowerCallStmts` emits sentinels only at print positions) discharges
   `hnosent` from `hnp`; that is the next proof slice, not a new gate.
4. ClifLower: `builtinCall` fn-match-first with both arms;
   `builtinCall_some` via by_cases+subst+per-arm `simp only [builtinCall]
   at h`; the exemption chain's h-shape is `¬(fn = A ∨ fn = B)` (NOT the
   ¬A ∧ ¬B conjunction — not defeq); ClifEmit's `allI64` call arm as the
   Bool-conjunction `(fn != A) && (fn != B)` so the enclosing
   `simp [allI64]` lands `hall` as the nested conjunction, discharged by
   `rcases (builtinCall_some hb).left` + `absurd h1 hall.left.1` /
   `absurd h2 hall.left.2`.
5. The ABI row: the cranelift `icmp` result is `i8`, so
   `ClifRender.callParamText` emits `(i8)` for `morph_print_bool`,
   the runtime's `morph_print_bool(v: i8)` takes i8, and the driver's
   `RUNTIME_BUILTINS` already declared `types::I8` — all three agree and
   the verifier passes.
6. `hasPrintSentinel`'s scan must CONTINUE past non-sentinel calls
   (`(fn == printHead) || hasPrintSentinel is`) — the early-return form
   silently misses sentinels behind a user call (caught by the probe).

Environment note: the dev-tree btrfs stalled all builds this session
(`folio_wait_bit_common`, disk 97% full, btrfs-cleaner running 5 days).
The working recipe: rsync the repo to /tmp/opencode/morphbuild excluding
`.lake/packages`, symlink packages back, build there — the full
Morph+Tests+exe suite drops from hours-stuck to ~7 minutes. Copy the
oleans back afterwards.

## Landed: the string-ABI foundations — stack materialization, validated (2026-12-03)

The string literal ABI is probed end to end through `morph-clif` (the same
de-risking pass the i8 row got before its Lean side landed): bytes packed
into i64 immediates, `ss0 = explicit_slot 8` + `v = stack_addr.i64 ss0` +
`store.i64 v10, v11` materialize them on the stack, and the call passes
(address, length) to the runtime. `morph-clif` compiles it; the binary
prints `hello`.

- Runtime: `morph_print_str(ptr: i64, len: i64)` — writes the bytes
  as-is + newline (UTF-8 well-formedness is the frontend's contract).
- Driver: `RUNTIME_BUILTINS` gains `("morph_print_str", [I64, I64])` —
  name-keyed, so existing artifacts' u0:N mappings are unaffected.
- cranelift 0.137's reader: `stack_store` is NOT in the text grammar
  (Unknown opcode); `stack_alloc` neither — the accepted forms are the
  static-slot decl `ssN = explicit_slot <bytes>` + `stack_addr.i64 ssN`
  + `store.i64 v, p`. The Lean render emits exactly that triple.
- Alignment: i64 stores at offset 0 of an 8-byte slot.

## Landed: print-string end to end (2026-12-04)

The string slice's Lean side is live on every path: `morph run` prints
string literals, `morph build` materializes them on the stack and calls
`morph_print_str`, and the differential is 18/18 native, 26/26 corpus,
0 sorry.

- ClifTarget: the `constBytes (dst) (payload)` instruction — `dst` is
  the slot-address register (`resultTyp = intType`, the simulated step
  binds a dummy int); `Instr.dst`/`resultTyp`/`step`/`step_resultTyp`
  arms included.
- ClifLower: `strBytes` (ASCII, codepoint = byte — non-ASCII refuses at
  the frontend, follow-up), the `.const dst (.string s)` encode arm →
  `.constBytes`, `builtinCall`'s str arm (two actuals),
  `builtinCall_some` as the Or-of-ANDS `((A ∨ B) ∧ 1) ∨ (C ∧ 2)`
  (mirroring `callResolved`'s shape — the consumers rcases it),
  `callResolved`'s str disjunct, the exemption chain's ¬(A ∨ B ∨ C)
  h-shape, `instrEncodes_some_resolved`'s string case → `True.intro`.
- ClifRender: `slotBytes`/`wordAt`/`constBytesLines`/`slotDeclsTexts`/
  `slotDelta`; `bodyText` threads the slot index; `renderFuncFor`
  emits the `ssN = explicit_slot` decls; fresh registers live in a
  per-materialization band `v2000 + 2000 * slot` (≈660 words each —
  the collision fix); word k ≥ 1 stores through an `iadd`-advanced
  address (the probe's store-all-at-base bug caught by the corpus).
  The token spec (`toksInstr`/`parseInstr`) gains the length-prefixed
  `constbytes` compound unit + `parseImms`/`parseImms_toksBytes`/
  `map_upcast_toNat` — the round trip stays total.
- HIRFunc: `printBuiltinStr` + `printBuiltinArgTys` (the positional
  row: str takes [stringType, intType]) + `printBuiltinArgOf`'s string
  arm; the `inferBody` gate compares actual-types position-wise;
  `substPrintCalls`'s sentinel arm handles the two-actual shape;
  `lowerCallStmts`'s print arm special-cases a string-literal argument
  (the two consts + the sentinel call — v1: literals only, variables
  follow with read-line).
- Proofs/Call/Correct: `lowerCallStmts`'s equation-lemma numbering
  shifted (+1 from the new inner match); the shadowed plain arms
  (exprStmt-e, varDecl-plain, assign-plain, returnStmt-e) still carry
  their not-app witnesses — pass them to the eq lemmas explicitly.
- The corpus: print_str.hum (a 5-byte and a 44-byte literal — the long
  one exercises the multi-word `iadd` chain) — 18/18 native, 26/26
  corpus.

## Landed: NUL-terminated strings + string variables (2026-12-04)

The string ABI collapsed to single-arg NUL-terminated: `morph_print_str`
takes the address; `strBytes` appends the NUL; the sentinel/print path
is FULLY GENERIC (the int/bool/string dispatch happens entirely in
`substPrintCalls` via `printBuiltinArgOf` on the actual's register type
— `lowerCallStmts`'s print arm has no type knowledge at all). String
VARIABLES work (`let s = "x"; print s` — the MIR const carries the
value, the gate types it stringType, the encode materializes at the
register) — 18/18 native, 26/26 corpus, 0 sorry. This shape unlocks
read-line: `morph_read_line() -> i64` (the address of a runtime-owned
NUL-terminated buffer) drops in with a one-row marshal entry.

- Proofs/Call/Correct: the equation numbers re-shifted (−1 from the
  special-case deletion): eq_2 = exprStmt-app (the if inside), eq_3 =
  exprStmt-e+hneg, eq_4 = varDecl-app, eq_5 = varDecl-e+hneg, eq_6 =
  assign-app, eq_7 = assign-e+hneg, eq_8 = returnStmt-app, eq_9 =
  returnStmt-e+hneg, eq_10 = nop. The rule that finally pinned them:
  PROBE `#check @lowerCallStmts.eq_N` unfiltered (the rg filter was
  eating the hypothesis lines and lying about the shapes).
- ClifRender: the fresh-register bands offset by the slot index
  (v2000 + 2000*slot — the duplicate-entity collision), word k ≥ 1
  stores at the iadd-advanced address (the store-all-at-base bug).

## Landed: read-line ABI + UTF-8 literals (2026-12-04)

The read-line native path is live and probe-validated:
`morph_read_line() -> i64` (the runtime-owned NUL-terminated line —
EOF reads the empty string), the driver's row with the RETURNS
plumbing (the (name, params, ret) triples — read_line returns I64),
the `builtinCall`'s zero-actual arm (the CLIF ret = intType — the
address register, machine-honest), `builtinCall_some` relaxed to
`args.length ≤ 1` with the fourth disjunct, the exemption chain's
quad-negation h-shape. UTF-8 literals: `utf8Bytes` (the 1-4 byte
shapes) replaces the ASCII codepoint map. The ABI probe: the
hand-written artifact (read → print_str → return 0) compiled and ran
under two piped stdins — each invocation read its own line.

## Landed: read-line's morph-run side (2026-12-04)

`morph run` handles `let line = read(); print line` end to end: the
interpreter's input-log (`readLogKey`, seeded by the runner from real
stdin via the Driver's `runProgram src input` param; the `readStep`
pops the head line — the print-log's mirror; the parser's zero-arg
calls carry a unit literal argument, so the readStep's pattern accepts
any single argument). The CLI gates the stdin read on the source
containing `read()`; the harness pins `</dev/null` on both runners
(EOF reads the empty string — deterministic). The corpus row waits
for the codegen side.

## The emission lemma — LANDED (a590e68, 2026-12-05)

`lowerCallProg_correct`'s `hnosent` hypothesis is GONE. The chain, all
machine-checked:

1. `hasPrintSentinel_append` — the scan distributes over `++`.
2. `lowerExprNoSentinel_aux` — the expression/block lowerings emit no
   call instructions at all. **The route that worked:**
   `lowerExpr.mutual_induct` with explicit `motive_1`/`motive_2` and 17
   positional minor premises (the same principle `lower_mono` uses).
   The plan's WellFoundedRecursion idea was unnecessary — the mutual
   functional-induction principle handles the nested inductive. Case
   shapes were copied verbatim from `lower_mono`.
3. `lowerExpr_noSentinel` / `lowerBlock_noSentinel` /
   `lowerArgs_noSentinel` — wrapper forms (implicit args).
4. `lowerCallStmts_noSentinel` — plain list induction (the
   `lowerCallStmts_total` skeleton): eq_2..eq_9 rewrites, the print arm
   and the read arm both vacuous under `hnp`, every callee call
   discharged via `hnames` + `findHIRFunc_mem`.
5. Wiring: the `hnames` binder replaces `hnosent`; the use site calls
   the lemma chain directly.

**Session lessons (for the next nested-inductive proof):**
- `obtain ⟨rfl, …, rfl⟩ := Option.some.inj h` substitutes in an
  unpredictable direction and ELIMINATES the case's fresh names — use
  `have hinj := Option.some.inj h` + `congrArg` projections instead
  (the `lowerCallStmts_total` nil-case pattern).
- `simp [hasPrintSentinel, …]` must include the def whenever a
  `.call` singleton needs unfolding before a `==`-hypothesis applies.
- The `returnStmt`-app arm emits ONE append (`ias ++ [call]`), the
  varDecl/assign call arms TWO (recursion tail follows).
- Scratch-iterate with `lake env lean /tmp/opencode/scratch.lean` —
  the full-module build costs the same but reports errors across all
  four lemmas at once.

The original plan (kept for reference; deviations noted above):


The discharge target: `lowerCallProg_correct`'s `hnosent` (the guarded
subst's `if_neg` at the lowerCallProg's-def's `hasPrintSentinel`-if)
derives from `hnp` via this chain:

1. `hasPrintSentinel_append (a b) : hasPrintSentinel (a ++ b) =
   hasPrintSentinel a || hasPrintSentinel b` — the trivial induction
   (the `.call` arm needs Bool.or_assoc).
2. `lowerExpr_noSentinel`: `lowerExpr ρ supply e = some (v, is, s') →
   hasPrintSentinel is = false` — the induction on e: the lit/var arms
   emit no calls at all (the .const-arm's catch-all recurses to []),
   the unop/binop arms chain via the append lemma. lowerExpr emits no
   `.call` constructors, period (the `.app` arm is `none`).
3. `lowerArgs_noSentinel`: the lowerArgs recursion, each element via 2.
4. `lowerCallStmts_noSentinel (tab ρ supply lastVal ss)
   (hnp : ∀ s ∈ ss, stmtNoPrint s)
   (hnames : ∀ f ∈ tab, f.name.name ≠ printHead) :
   ∀ ρ' v is s', lowerCallStmts ... = some (ρ', v, is, s') →
   hasPrintSentinel is = false` — the induction on ss; the arms:
   - exprStmt-app print-cond-pos: VACUOUS via hnp (the fid.name ≠
     printHead destruction, the hnp_inst.1 hcon pattern).
   - exprStmt-app print-cond-neg: the else is `none` — h : none = some
     contradiction.
   - exprStmt-e: lowerExpr_noSentinel (ie) + ih (ie') + the append ×2.
   - varDecl-app: findHIRFunc's some-arm: the callee call's name =
     f.name.name — the sentinel check via hnames + f.name = fid (the
     findHIRFunc if_pos injection). the findHIRFunc's none-arm: THE
     READ-IF — morph_read_line ≠ printHead, no sentinel, the ia' via ih.
   - varDecl-e/assign's/returnStmt's: the same shapes.
   - nop: [] ✓.

**The hnames side-condition is the key discovery**: the callee calls
emit `f.name.name`, so the lemma needs the user-function table's names
to exclude the sentinel. This holds because source identifiers cannot
contain `:` (the lexer's grammar), but it is not yet a Lean-level fact —
the hypothesis is stated (the SPARK-style precondition) rather than
discharged. The `findHIRFunc`-resolution lemma (`findHIRFunc tab fid =
some f → f.name = fid`) is the only supporting fact needed.

5. The wiring: `lowerCallProg_correct` gains `hnames`, passes it to
   `lowerCallStmts_noSentinel`, and discharges `hnosent` at its
   lowerCallStmts_total call site.

## Landed: the delivery pump — ADR-036 Reading B in the tree (cc76c5e, 2026-12-07)

- `stepActor` delivers: nonempty mailbox → the head bound as `"msg"`
  (`Context.empty` extended with `fvs := [("msg", msg)]`), success
  consumes the head (mailbox := tail), failure returns the system
  verbatim (the re-pend — the robust retry); empty mailbox → the empty
  context exactly as Reading A. The evaluator is untouched (purity, the
  D-4 oracle contract).
- `DeadlockWitness` gains `ctx` (the step's evaluation context — the
  delivered context or the empty one). `actors_progress` and the
  containment theorem gain the mailbox-case layer (4 leaves each).
- WFActors/bounded preservations gain the mailbox-case layer; mailbox
  preservation restated in TAIL FORM (`a.mailbox = a₀.mailbox ∨
  a.mailbox = a₀.mailbox.drop 1`) — the second disjunct is the pump at
  work. The lookup strong form + `find?_set_mailbox` RETIRED (the
  tail-form disjunction plus WFActors is the per-id scoping).
- `ActorStmts` grows `fvarMsg` (totality-preserving under the delivered
  context); `actorStmts_eval_some` scopes via the inductive
  `FragmentIn` (the delivered backing constructor + member-wise
  constructors — the blockV IH takes each member's own scoping verbatim,
  which a per-expression hypothesis cannot give); `FragmentIn.delivered`
  backs any expression in a delivered context without recursing over
  Expr. `stepActor_stepped_of_fragment` states the nil-side scoping
  (`FragmentIn Context.empty a.state`).
- Executable pins: delivered-and-consumed, delivered-binding visible
  (`.fvar "msg"` state evaluates to the delivered message), re-pend
  verbatim (contained, witnessed — the witness's ctx is the delivered
  context).
- Gates at cc76c5e: full Lean suite exit 0, 0 sorries, 22/22 native,
  30/30 corpus.
- The tactic lessons (the first attempt's mysteries, resolved): `split`
  fires on the OUTERMOST match (give every layer its own split: pool →
  mailbox → eval); projections on explicit tuples do not reduce
  syntactically (whnf-ing tactics get through, rcases patterns may not —
  use `have hproj := rfl` transports or `show`); `rw` does not close
  non-Eq goals (the trailing `exact h` is load-bearing); the
  `FragmentIn` inductive is the scoping shape the induction consumes.
  Full record in ADR-036.

## Landed: the D5 groundwork — the evaluator-agreement engine (2026-12-08)

- `Morph/Noninterference.lean`: `CtxAgree` (the two-context agreement:
  the bound-variable stacks equal + the free-variable bindings pairwise
  equal per name), `CtxAgree_pushBv`/`_pushBvs` (the binding-discipline
  preserved through the context-growth), `bind_congr`/`mapM_agree`
  (the congruences), and **`eval_agree`** — the two-run agreement: for
  agreeing contexts, the evaluator returns the same value for the same
  expression, at the same fuel. The proof is the fuel induction over
  the full evaluator (28 arms); the non-structural `forLoop`/`match_`
  recursions are exactly what the fuel induction carries (the term
  induction cannot — those arms recurse at the same term-size).
- **The closure-soundness finding** (recorded; shapes the taint-side
  next slice): static reference-tracking noninterference is UNSOUND
  for higher-order closures — a closure's free references resolve at
  the CALL site, so a low-tainted `f(x)` can differ across
  high-binding-differing contexts through the closure body. The sound
  taint-path: the first-order fragment (no `lam`/`app`/`pipe`), where
  the static references bound the reads. The next D5 slice lands
  `FirstOrder` + the refs-restricted low-agreement theorem over it,
  consuming `eval_agree` verbatim.
- The OCap side: the evaluator's ref-arms are D-9 placeholders (loc 0 /
  unit); the OCap bridge waits for the store semantics.
- Pins: the executable agreement pins (pairwise-equal bindings give the
  same evaluation, any program, any fuel).
- Gates: full Lean suite exit 0, 0 sorries, 22/22 native, 30/30 corpus.

## Landed: the D5 statement — first-order noninterference (8078d96, 2026-12-08)

- `FirstOrder`: the fragment excluding `lam`/`app`/`pipe` (the
  closure-soundness finding: a closure's free references resolve at the
  call site) and `match_` (pattern bindings carry the scrutinee VALUE's
  taint). `forLoop`/`let_` stay (the pushed values are equal across the
  runs by the sub-agreement).
- `fvars` (mutual with `fvarsList`/`fvarsBranches`): the static
  reference set; `fvarsList_mem`/`fvarsList_mpr` the membership bridge.
- `CtxAgreeLow` (the pub-restricted agreement) + `CtxAgreeLow_pushBv`.
- **`eval_low_agree`**: a first-order program whose references are all
  pub evaluates identically from contexts agreeing on the pub bindings.
  Fuel induction over the fragment; the pushed-binding arms recurse with
  the low-agreement; the map-shaped arms via the membership-carrying
  `mapM_agree`.
- The executable pin: a pub-referencing arithmetic program under the
  constant-pub policy.
- The OCap side remains blocked on the store semantics (the
  evaluator's ref arms are D-9 placeholders — the bridge lands with
  Memory.lean's store). D6 is the maintainer sign-off process.
- Gates: full Lean suite exit 0, 0 sorries, 22/22 native, 30/30 corpus.
- Tactic lessons (new): `induction ... generalizing` RE-INTRODUCES the
  generalized variables in each case (never `intro` them again);
  `mapM_agree` needs the membership premise to scale to member-dependent
  hypotheses; anonymous-constructor disjunctions need the exact
  right-nesting (inspect the goal's assoc); a `mutual` block cannot mix
  defs and theorems.

## Landed: the heap view — ADR-037's bridge (6b2982c, 2026-12-08)

- `Morph/HeapView.lean`: `HeapView h m` (the Heap↔Memory agreement:
  `h.length = m.nextBlockId`; each heap entry has a memory block with the
  same id, size, and alive↔allocated; the memory's ids distinct and
  below the fresh id), `heapAlloc_view`/`heapFree_view` (allocation and
  deallocation preserve it), and the block-list tools
  (`mem_of_findBlock?`, `findBlock?_isSome_of_mem`,
  `eq_of_mem_of_id_eq`, the update-block membership pair).
- The MemoryModel classification recorded in its header: 7 lemmas
  bridged to `Morph.Memory` (project-referencing), 27 spec-standalone.
  No lemma deleted — the explicit verdict ADR-037 requires.
- The environment note: `.lake` was lost mid-session (the flapping tree /
  cache reaping); recovered by symlinking the pinned package clones from
  an existing worktree (/home/wyatt/morph-wt) and rebuilding the project
  library (501 jobs).
- Gates: the Morph library build exit 0, 0 sorries, 22/22 native,
  30/30 corpus.

## Landed: the D1 memory core + the store-threading decision (2026-12-08)

- `Memory.readByte`/`Memory.writeByte` (the authority's accessors; the
  write is gated on allocation — a freed block is unwritable, the
  unreadability contract's twin).
- `writeByte_preserves` (+ `findBlock?_all`): the missing leg of
  `HeapSafe`'s preservation trio — allocate, free, write all
  preserved.
- **ADR-039**: the store threading decision — `evalWithFuel` stays
  pure; a store-aware `evalStore` lives beside it over the `RefStmts`
  fragment, bridged by the frame lemma (`evalStore = evalWithFuel` with
  the store threaded unchanged outside the fragment). The alternatives
  (store parameter, state monad, store-in-context, global mutable)
  rejected with reasons.
- Gates: the Morph library build exit 0, 0 sorries, 22/22 native,
  30/30 corpus.

## Landed: the store-aware evaluator (ADR-039's landing head, 2026-12-08)

- `Morph/StoreEval.lean`: `hasRef` (the store-touch detector, mutual
  over lists/branches), `RefStmts` (the store fragment: the ref
  constructors nested over fragment members, the pure leaves),
  `valueToByte` (the first slice's encoding: the integer's low byte,
  booleans 0/1, else undefined), and `evalStore` (the store-threaded
  evaluator: the five ref arms over the authority's accessors, the
  pure leaves, the catch-all delegation).
- **`evalStore_frame`**: for store-free expressions, `evalStore` is
  the pure evaluator with the store threaded unchanged — the bridge
  that keeps every existing theorem's scope (proved wholesale by cases
  on the expression, the ref constructors excluded by `hasRef`).
- Executable pins: create → the fresh location; store-then-read → the
  byte roundtrips; free → the block is no longer allocated.
- Gates: Morph library 503 jobs exit 0, 0 sorries, 22/22 native,
  30/30 corpus.

## Recorded: D2's agreement (ADR-040) + a correction (2026-12-08)

- D2 was already COMPLETE in the tree (S8): `Morph/BorrowHeap.lean`'s
  projection (`heapOf : Provenances → Option Memory`) and
  `wfBorrow_heapSafe_of_projection` (a projected heap is `HeapSafe`),
  premise-free in the core. An earlier ADR-040 draft proposed a
  redundant resolution relation without reading the module first; the
  ADR now records the actual decision.
- The stage-1 finding (recorded): `WFBorrow` holds of EVERY loan list
  (`WFBorrow_of_any`) — the distinctness premise is vacuous at stage 1;
  the NLL kill (stage 2) is what makes it real. Open, named.
- The lesson (again, in the ledger): read the target module before
  writing a "new" one — `Morph/BorrowHeap.lean` was an existing tracked
  file (the overwrite was caught by the build and reverted via git).
- Gates: Morph library 502 jobs exit 0, 0 sorries.

## Landed: the OCap groundwork + ADR-041 (2026-12-08)

- `refCreate_loc_live` (StoreEval): any location a creation returns
  names a live block — authority is only minted, never fabricated.
- `refCast_eq`: casting returns the operand's value and store verbatim
  — it re-tags, it never moves.
- **ADR-041**: the OCap bridge's three steps — (1) the no-ambient-
  authority facts (landed), (2) the per-block capability record as an
  authority extension with the typed ABI (open decision), (3) the OCap
  noninterference over `evalStore` (the last Stage-D item, consuming
  D5's taint engine).
- Gates: Morph library 503 jobs exit 0, 0 sorries, 22/22 native,
  30/30 corpus.

## Landed: the liveness invariant (ADR-041's next slice, 2026-12-09)

- `IdsBelow` (the store's allocation invariant: every id below the
  cursor exists) with `IdsBelow_empty`, `IdsBelow_allocate`,
  `IdsBelow_free`, `IdsBelow_writeByte` (+ `mem_updateBlock_fst`, the
  update's id-survival).
- `RefStmtsStrict`: the strict store fragment (no free-variable sources,
  literals never `.loc`) — the fragment in which returned locations
  are provably minted.
- **`evalStore_loc_live`**: a strict-fragment evaluation from an
  `IdsBelow` store returns an `IdsBelow` store, and any location it
  returns names a live block — no ambient authority, proved by fuel
  induction over the fragment.
- The flap incident: the tree lost `.lake` and restored an older
  StoreEval mid-session (the repeated server restarts); the file was
  re-verified and committed immediately after.
- Gates: Morph library 503 jobs exit 0, 0 sorries, 22/22 native,
  30/30 corpus.

## Landed: the stage-2 borrow invariant (NLL's content, 2026-12-09)

- `Overlaps_comm`: the syntactic overlap is symmetric.
- **`WFBorrow2`**: the live loan set is pairwise conflict-free (no two
  distinct loans overlap at incompatible capabilities) — the invariant
  `WFBorrow` (stage 1) only approximates vacuously (`WFBorrow_of_any`).
- **`WFBorrow2_kill`**: killing preserves it (the live set shrinks);
  **`WFBorrow2_admit`**: the checker's `noConflictingLoanBool` verdict
  maintains it on admission — the checker and the invariant now agree
  in both directions of use.
- Non-vacuity pins: two shared borrows of one place coexist; a mutable
  and a shared borrow of one place do not.
- Gates: Morph library 502 jobs exit 0, 0 sorries, 22/22 native,
  30/30 corpus.

## Landed: the capability record (ADR-042's first slice, 2026-12-09)

- `Memory.Block.rights` (the access rights: iso/val/ref), minted full by
  `Block.make`; `canRead` (shared or exclusive) and `canWrite`
  (exclusive only); `readByte`/`writeByte` gated on them.
- `writeByte_changed_authorized`: a write that changes a block's bytes
  was permitted (the block held iso) — the OCap authorization lemma.
- **ADR-042**: the rights record and the access rule decided; the
  attenuation (the cast narrowing) and the rights-monotonicity induction
  are the queued next slice (the cast stays identity until then —
  `refCast_eq` re-proved); the typed ABI layout explicitly deferred to
  the slice that replaces the one-byte cell.
- Gates: Morph library 502 jobs exit 0, 0 sorries, 22/22 native,
  30/30 corpus.

## Landed: the cast attenuation + rights monotonicity (ADR-042's second slice, 2026-12-09)

- `castAt`: the cast step factored out — a cast at a location
  attenuates the block's rights to exactly `cap` when held and refuses
  otherwise; a cast of a non-location is the identity.
- `castAt_spec` (the value is the operand's; the store is unchanged or
  narrowed at the returned location to `[cap]`) and `castAt_getBlock?`
  (the cast never removes a block).
- `refCast_spec` replaces `refCast_eq`: a successful cast decomposes into
  the operand's evaluation and the cast step; the liveness theorem's cast
  arm is re-proved through it.
- `IdsFresh` (the cursor bound as a Prop) preserved by allocation, free,
  write and the cast; `RightsMono` (every pre-existing block survives
  with a sublist of its rights) with `refl`/`trans` and per-op views
  (`allocate_rights`, `free_rights`, `writeByte_rights`, `castAt_rights`).
- **`evalStore_rights_mono`**: the no-escalation theorem, by fuel
  induction over the whole `RefStmts` fragment — pure leaves keep the
  store, allocation mints below the cursor, free/write keep rights, the
  cast narrows, and the nested ref forms compose through the IH.
- `findBlock?_cons_self`/`_ne`, `getBlock?_updateBlock_eq`/`_ne`,
  `getBlock?_updateBlock_some` (the block-list transport the store ops
  share); `cap_eq_of_beq`/`cap_mem_of_contains` (the capability list's
  executable membership, lawful by cases since `Capability` carries no
  `LawfulBEq` instance).
- Pins updated: a cast to `val` narrows to `[.val]`; the attenuation
  chain (val then iso) refuses.
- Gates: Morph library 502 jobs exit 0, 0 sorries, 22/22 native,
  30/30 corpus.

## Landed: the OCap noninterference (ADR-041 step 3, the closed fragment, 2026-12-09)

- `AgreeOn` (store agreement on a block set) and `OCapBisim` (agreement at
  and above the initial cursor — everything a strict program can name — on
  the attacker's blocks, plus cursor equality and its lower bound).
- The store-operation bisimulations: `OCapBisim.allocate`, `.writeByte`,
  `.free`, `.castAt_step` — each shows the two runs of the operation agree
  on the observation relation, the cast through its attenuation spec.
  Their supporting views: `readByte_agree`, `writeByte_getBlock?_self`/`_ne`,
  `free_getBlock?_self`/`_ne`, `castAt_getBlock?_self`/`_ne`, and the
  refusal facts `castAt_eq_none_of_getBlock?_none`/`_of_contains_false`.
- **`evalStore_ocap_ni_aux`**: the two-run bisimulation over the strict
  fragment by fuel induction — two bisimilar stores evaluating the same
  program return the same value, stay bisimilar, and every returned
  location is at or above the initial cursor (the minting bound the next
  operation needs).
- **`evalStore_ocap_ni`**: the statement. A strict-fragment program has no
  ambient authority: it can only name blocks it mints itself. Two stores
  that agree on the attacker's blocks `S` (all below the cursor) and start
  at the same cursor return the same value, and `S` is untouched after.
- `bind_some_spec` (a successful bind splits) and the strengthened
  `castAt_spec` (the narrowed case names the location) as the cast's
  reusable interface.
- Gates: Morph library 502 jobs exit 0, 0 sorries, 22/22 native,
  30/30 corpus.

## Landed: OCap noninterference over the open fragment (ADR-041 step 3, 2026-12-09)

- `RefStmtsNI`: the NI fragment — context reads are authority the caller
  hands in, but a literal never carries a location (a raw location literal
  would name a block with no authority behind it).
- The bisimulation generalized: `evalStore_ocap_ni_aux` covers
  `RefStmtsNI` with the context hypotheses (a location a `getBv?`/`getFv?`
  value can be is an attacker block); every returned location is minted or
  an attacker block.
- **`evalStore_ocap_ni`**: a program has no ambient authority — it names
  only blocks it mints itself or blocks the context hands it. Two stores
  agreeing on the attacker's blocks and starting at the same cursor return
  the same value, and the attacker's blocks are untouched.
- The typed-ABI finding (ADR-042): the compiler's codegen lowers only the
  i64/i8 I/O subset and the runtime has no reference representation —
  there is no ABI story for references to ground a typed layout on, so the
  layout decision stays with the slice that replaces the one-byte cell.
- Gates: Morph library 502 jobs exit 0, 0 sorries, 22/22 native,
  30/30 corpus.

## Landed: the store-invariant bridge (2026-12-09)

- `mem_of_getBlock?`: a block the store resolves is in its list.
- `IdsFresh_of_heapSafe`: `HeapSafe`'s freshness clause is the cursor
  invariant — the OCap noninterference's premises follow from the store
  invariant the rest of the project already maintains.

## Landed: a run keeps the store safe (2026-12-09)

- **`evalStore_heapSafe`**: every `RefStmts` evaluation preserves
  `HeapSafe` — the per-operation S5/S6 preservation lemmas composed
  through the evaluator by fuel induction (read leaves the store, write/
  free/allocate preserve it, the cast only narrows rights).
- `castAt_heapSafe` with `blockBacked_rights`/`blockScrubbed_rights`: a
  rights-only update keeps backing and scrubbing; `updateBlock_ids` keeps
  freshness.
- With `IdsFresh_of_heapSafe`, the OCap noninterference's premises and the
  memory-safety invariant now hold on the same runs.
- Gates: Morph library 502 jobs exit 0, 0 sorries, 22/22 native,
  30/30 corpus.

## Landed: the store-threaded actor step (ADR-037's integration, 2026-12-09)

- `sendDispatchStore`, `stepStateStore`, `stepActorStore` (new module
  `Morph/ActorStore.lean`): the actor step's evaluation arms run against
  the store authority (`Memory`) and the store threads through every arm.
- **The bridge** (`stepActorStore_eq_pure`): for store-free states the
  store-threaded step is the pure step with the store threaded unchanged
  — via `sendOperands?_hasRef` and `sendDispatchStore_eq_pure` (each
  evaluation is the pure one by the frame lemma). Every existing D3/D4
  theorem keeps its scope; `stepActorStore_preserves_bounded` is the
  transfer demonstrated on ADR-035's mailbox invariant.
- **The store side** (`stepActorStore_store`): a fragment-member step
  preserves `HeapSafe`, the cursor invariant, and rights monotonicity
  (projection form + transport along the step's equation).
- Queued: the mailbox layer (delivery, preservation, boundedness, the
  deadlock bridge) re-proved for the store fragment itself, where actor
  states touch the store.
- Gates: Morph library 503 jobs exit 0, 0 sorries, 22/22 native,
  30/30 corpus.

## Landed: the mailbox layer on the store-threaded step (2026-12-10)

- `sendDispatchStore_success`: a send success over the store is a gated
  `trySend` on the consuming set with the store threaded (the operands
  evaluated store-aware, the append landed).
- **`stepActorStore_preserves_mailboxes`**: the D3 mailbox discipline
  replayed for the store-threaded pump — every resulting mailbox is an
  original one, its tail, or one with a sent message appended; the store
  threads along and changes none of it. The proof reuses the pure-side
  system lemmas (`mem_set_eq_or_mem`, `trySend_success_mailboxes`) and
  differs only in the evaluation case splits.
- Gates: Morph library 503 jobs exit 0, 0 sorries, 22/22 native,
  30/30 corpus.

## Landed: `WFActors` and boundedness on the store-threaded step (2026-12-10)

- `stepActorStore_preserves_WFActors`: the id-uniqueness invariant survives
  the store-threaded pump (the set update keeps the id map; `trySend`
  keeps it).
- **`stepActorStore_preserves_bounded`**: ADR-035's mailbox boundedness
  preserved directly on the store-threaded step (the capacity gate binds
  every updated actor under `WFActors`), no longer only through the
  bridge. The bridge's transfer is kept as
  `stepActorStore_preserves_bounded_of_pure`.
- Gates: Morph library 503 jobs exit 0, 0 sorries, 22/22 native,
  30/30 corpus.

## Landed: the stuck-step shape on the store-threaded step (2026-12-10)

- `stepActorStore_stuck_eq`: a stuck outcome is the system and the store
  verbatim — the D4 bridge's foundation on the store-threaded pump.

## Landed: the store's exact id set (M5's first half, 2026-12-10)

- `getBlock?_some_of_mem`: a listed block is resolvable.
- `IdsBelow_getBlock?_some`: every id below the cursor resolves.
- **`getBlock?_iff_of_invariants`**: under both cursor invariants a block
  resolves at an id exactly when the id is below the cursor — the two
  invariants are complementary halves of one exact-set statement.

## Landed: the update's id-map invariance (M5's second half, 2026-12-10)

- `updateBlock_fst_map`: `updateBlock` never renames a pair — the id map of
  the block list is verbatim after any update. With the exact id set, the
  store's canonical form is now complete: the id map is fixed by the
  operations, so duplicates can only be inherited, never created.

## Landed: the frame lemma's pins (M13, 2026-12-10)

- Four executable pins (literal, binary operator, conditional, `let` with a
  bound variable) that `evalStore` on a store-free expression is the pure
  evaluator with the store threaded unchanged — the ADR-039 bridge's
  regression tests, one per pure arm shape.

## Landed: store determinism and congruence (M10, 2026-12-10)

- `AgreeOn.refl`/`symm`/`trans`/`mono`/`getBlock?`: the agreement relation
  is an equivalence with monotone scope and yields the lookup equality at
  any agreed id — the algebra the bisimulations reuse.
- `evalStore_congr` (equal arguments evaluate equally) and
  `evalStore_det` (two results of one evaluation are equal): the
  determinism step of the two-run proofs, named.

## Landed: the store as an access graph (M4, ADR-041 step 2, 2026-12-10)

- `Morph/Specs/SecurityOCap/StoreGraph.lean`: the OCap spec's
  `AccessGraph` instantiated over the store — nodes are the context root
  plus every listed block, edges are one root edge per allocated block.
- `storeGraph_edges_valid`/`storeGraph_well_formed`: the instantiation is a
  well-formed graph.
- **`allowed_root_iff`**: `Allowed` at the root is exactly the store's
  allocation predicate on a listed id; with
  `allowed_root_getBlock?`/`allowed_root_of_getBlock?` it is exactly the
  rights predicate on a resolved block.
- `storeGraph_connectivity`: the spec's enforcement theorem transferred.

## Landed: the paren-comma multi-actual call form (C3, 2026-12-10)

- `parseAppArgs`: a parenthesised tuple in argument position contributes
  its elements as separate actuals — `f(a, b)` is `f a b` (a tuple
  actual needs binding it first: `let t = (a, b); f t`). Zero/one-actual
  forms unchanged (`read()`, `str(42)`).
- `tests/codegen/corpus/paren_call.hum` + manifest row: `add(2, 3)`
  agrees at 5 in the corpus (31/31) and natively (23/23).
- The parser's fuel-monotonicity proofs are unchanged and still pass: the
  expansion only rewrites the accumulator of the same recursive call.

## Landed: unary minus in the compiler (C4, 2026-12-10)

- `HIRLower.desugarUnop`: unary minus lowers to `0 - e` in the HIR (the
  backend has no unary negation instruction; `0 - n = -n` on integers),
  with `desugarUnop_sub`/`desugarUnop_of_ne`.
- `HIREval.evalHIR_preservation`: the unop case split on `op = .sub`; the
  desugared branch is proved by `evalUnop .sub = evalBinop .sub 0` on
  integers (and both refuse off integers).
- `unary_minus.hum` moved from the rejects to the corpus: `-7` agrees
  natively (24/24) and in the corpus (31/31).

## Landed: the multi-step store invariant (M12, 2026-12-10)

- `evalStoreSeq`: a sequence of expressions evaluated in order with the
  store threaded — the multi-step shape of a statement list.
- **`evalStoreSeq_rights_mono`**: a whole sequence keeps the cursor
  invariant and can only attenuate rights (the single-step
  `evalStore_rights_mono` iterated through `RightsMono.trans`).
- **`evalStoreSeq_heapSafe`** (`Morph/Proofs/Memory/Safety.lean`): a whole
  sequence keeps `HeapSafe` (the single-step `evalStore_heapSafe`
  lifted).

## Landed: the go-live property (M14, 2026-12-10)

- `RefStmtsStrict.toNI`: the strict fragment is an instance of the NI
  fragment (a strict program never consults the context for authority).
- `OCapBisim.of_agree` (factored out of `evalStore_ocap_ni`'s proof):
  agreement on `S` at fresh cursors gives the observation relation.
- **`evalStore_ocap_ni_strict`**: for a closed strict program every
  context premise is vacuous, so noninterference applies to any attacker
  set below the cursor, and the minting bound attributes every returned
  location to the minting side (`next0 ≤ id`) or to the attacker set.

## Landed: the heap lookup view lemma (M9, 2026-12-10)

- **`heapLookup_view`**: under `HeapView h m`, a heap lookup resolves the
  same id in the store authority with the same size and the
  alive/allocated correspondence — the found block is THE block, by
  distinct ids. With `heapAlloc_view`/`heapFree_view` every `Heap`
  operation now tracks `Memory`.

## Landed: the send dispatch's store invariant (M11, 2026-12-10)

- **`sendDispatchStore_store`**: with fragment operands, a successful send
  dispatch returns a `HeapSafe` store that keeps the cursor invariant and
  only attenuates rights — the operand fragment's store facts, composed
  from the two operand evaluations.

## Landed: the differential corpus generator (C10, 2026-12-10)

- `tests/codegen/gen.py`: refresh mode rewrites the measured columns of
  `manifest.tsv` (the `morph run` value) and `rejects.tsv` (the exact
  `morph build` stderr) from the binary — an expectation is never
  hand-guessed; check mode verifies the recorded columns, that every
  corpus file is attributed to a feature, and that every feature has a
  case.
- `tests/codegen/features.tsv`: the feature map (25 features over the 24
  accepted cases).
- `gen.py --check`: 31/31 cases agree, 25 features covered.

## Landed: runtime concurrency property tests (R3/R4, 2026-12-10)

- `runtime/tests/concurrency_properties.rs` (integration tests, public API
  only): MPSC FIFO, bounded `try_push` backpressure, clone sharing,
  concurrent producers losing nothing, blocking push woken by a pop; the
  deque's owner-LIFO / thief-FIFO split and a concurrent steal stress test
  (every element stolen exactly once); the scheduler's victim rotation
  and self-steal refusal.
- `cargo test -p morph-runtime`: 64 unit + 11 integration tests pass.

## Landed: the D4 witness over the store (M1, 2026-12-10)

- The design gap resolved: the witness is indexed by the store and its
  refusals are the store-aware ones.
- `SendRefusalStore`: the send form with a refused store dispatch (an
  operand's evaluation or typing, or the capacity gate).
- `DeadlockWitnessStore`: the scheduled actor, its context, the store,
  and either a failed `evalStore` or a refused send.
- **`actors_progress_store`**: a stuck store step is witnessed (no
  `WFActors` needed), and `systemDeadlocked_witnessed_store` is the
  D3/D4 bridge over the store.

## Landed: progress on the store step (M2, 2026-12-10)

- `NeverRefuses`: the fragment the store evaluator cannot refuse —
  literals, lambdas, `none` — and `NeverRefuses.evalStore` (a member
  evaluates in one step under any store and context).
- `sendOperands?_neverRefuses`: a never-refusing state is not a send form.
- **`stepActorStore_progress`**: a system whose actor states are all in
  that fragment always steps (the empty pool included) — no stuck step
  can exist, so the D4 witness is necessarily absent.

## Landed: the benchmark suite (R6, 2026-12-10)

- `scripts/bench.sh`: five benchmarks over the three surfaces — the
  proofs' build (`lake build Morph` incremental, the CLI), the compiler
  (`morph run` and `morph build --codegen=cranelift` over the whole
  corpus), and the runtime test suite — each the median of N runs
  (default 3) written as a markdown report to `.reports/bench/report.md`
  (gitignored). Numbers are machine-specific; the point is the trend
  across commits.

## Landed: the incremental build cache (C12, 2026-12-10)

- `Main.lean`: the `build --codegen=cranelift` path is content-addressed
  and path-independent — the key hashes the source, the compiler version,
  and the running binary's own stamp (a rebuilt compiler never hits an old
  entry), and a hit must match the stored source byte-for-byte (the hash
  selects, the comparison decides). The cache lives in `.morph-cache`
  beside the input (gitignored) and is silently skipped on any IO error.
- A corpus-sized run: cold 412 ms, warm 315 ms over 24 builds; the warm
  artifact is byte-identical.

## Landed: the benchmark dashboard (T6, 2026-12-10)

- `scripts/bench.sh` now renders the same measured rows twice: the
  markdown report (`.reports/bench/report.md`) and a self-contained
  dashboard page (`.reports/bench/report.html`) — a table with bars scaled
  to the slowest benchmark, no external assets.

## Landed: the diagnostics explainer and the error corpus (C9, 2026-12-10)

- `TypeChecker.explainType`/`explainArgs`: a best-effort explanation of a
  synthesis failure — the deepest failing subexpression and the local
  reason (unbound variable or de Bruijn index, operator operand types,
  non-bool condition, mismatched branches, applying a non-function, the
  lambda-needs-a-type case, heterogeneous arrays, non-array indexing,
  non-struct field access, the store forms, `match`'s missing rule, the
  empty block) — with an honest generic fallback.
- `formatTypeError` now reports `Type error: <explanation>` instead of the
  bare AST dump; `morph check` surfaces it verbatim.
- The error corpus: 15 golden message tests in `Morph/Tests/Typing.lean`
  plus the updated `Morph/Tests/Driver.lean` goldens, pinned with
  `native_decide` so any message change is deliberate.

## Landed: the docs site (T5, 2026-12-10)

- `site/docs/language.html`: the language guide — values and types,
  expressions and statements, the store and capabilities, the runtime, and
  what is verified.
- `site/docs/api.html`: the API reference, generated from every Lean
  module's first doc block by `scripts/gen-site-api.py` (319 modules,
  grouped by area, tests last).
- `scripts/build-site.sh` + `scripts/check-site-links.py`: the site build —
  regenerate the API page and prove every internal link resolves (73 links
  across 8 pages), so the Pages deploy of `site/` is consistent.

## Landed: the store representation in Rust (R1, 2026-12-10)

- `runtime/src/store.rs`: the Rust mirror of `Morph.Memory` — `Block`
  (id, size, three-state `MemByte` bytes, state, alignment, rights),
  `Capability` (`Iso`/`Val`/`Ref`), and `Store` with the checked accessors:
  read needs allocated + read right + in bounds, write the exclusive right,
  free scrubs and marks freed, cast only attenuates, and `heap_safe` is the
  model's `HeapSafe`.
- Eight unit tests (minting, roundtrip, bounds, use-after-free, cast
  attenuation, the safety invariant); `cargo test -p morph-runtime` is 72
  unit + 11 integration tests, clippy clean.

## Landed: the formatter's round trip (T2, 2026-12-10)

- The parser accepts the formatter's canonical output: `#n` is the raw de
  Bruijn index and `fn n -> body` is the binder-count lambda, so
  `fmt`'s printed program parses back to the same tree.
- The renderer terminates `return`/`break`/`continue` with their `;` and
  `joinStmts` drops the separator after them (the parser requires it);
  `renderCode` uses the same joiner.
- `tests/format-roundtrip.sh`: for every corpus program, `fmt` is
  idempotent and preserves the interpreter's value — 24/24 stable.
- Three new `fmt` goldens (the de Bruijn binder form in and out, the `#n`
  atom).

## Landed: the ABI marshal/unmarshal (R5, 2026-12-10)

- `Morph/Runtime.lean`: the byte encoding is completed — integers are
  eight little-endian two's-complement bytes, booleans one byte, strings
  UTF-8 plus NUL, pointers a block id and an `Int` offset as two 8-byte
  fields, unit no bytes; `unmarshal` decodes instead of ignoring its
  input.
- The proved core: `bytesNat_natBytes` (the digit reassembly, via the
  carry step `mod_step`), `natToInt_intToNat` and `intToNat_natToInt`
  (the signed i64 reading both ways), and `bytesInt_intBytes` (the
  integer byte round trip over the i64 range).
- `Morph/Tests/RuntimeABI.lean`: the executable pins at the i64
  boundaries and every marshaled type end to end (the `ByteArray`
  carrier is opaque to the kernel, so the value-level round trips are
  `native_decide` pins while the byte-level ones are theorems).

## Landed: float and pointer source syntax (C13, 2026-12-10)

- The lexer keeps a fractional part in the same literal (`1.5`) but leaves
  `1.foo` as a field access; `parseFloatLit` is the exact decimal reading
  (the concatenated digits as mantissa, the fractional length as the
  exponent).
- `ptr(n)` is the canonical pointer literal (the form the renderer emits);
  `loc(n)` is deliberately NOT source syntax — a raw location literal
  would name a block with no authority behind it (the OCap fragment's
  premise).
- Tests: six Driver goldens (float arithmetic, comparison, `let`, the
  `fmt` fixpoint in both directions, the pointer fixpoint) and two corpus
  rejects recording the codegen boundary (33/33 cases, 24/24 native, the
  formatter 24/24 stable).

## Landed: ADR-043 and the store ABI (C1's first slice, 2026-12-10)

- **ADR-043** (Proposed, dated default 2027-01-31): the reference
  lowering — references are block ids in the i64 class, the five ref
  operations are runtime calls over the global store, the CLIF model gains
  the MIR's memory instructions as call-shaped instructions with a
  store-threaded step beside the pure one, the typed cell is ADR-042's
  deferred layout, and the slice order ends in native store programs.
- `runtime/src/store_ffi.rs`: the C ABI over the R1 store —
  `morph_ref_create/load/store/free/cast`, refusals as values (`-1`/`1`),
  the store global behind a mutex (ADR-043 §2). Six tests; 78 + 11 tests
  pass, clippy clean.
- `Block::free` now uses `bytes.fill` (the clippy tidy of R1's loop).

## Landed: the store-threaded MIR step (C1's second slice, 2026-12-10)

- `Morph/MIRStore.lean`: `layoutOf` (the word layout ADR-043 shares),
  `touchesStore`, and `evalInstrStore` — the MIR step over the `Memory`
  authority (allocation at the cursor, load/store through the checked
  accessors, free scrubbing; every other instruction the pure step with
  the store threaded).
- **`evalInstrStore_pure`**: off the memory instructions the store step is
  `MIR.evalInstr` with the store unchanged — every pure theorem keeps its
  scope.
- **`evalInstrStore_heapSafe`**: a step keeps `HeapSafe` (allocation, the
  checked write, and free each by their landed preservation theorem).

## Landed: the MIR step's rights invariant (C1's second slice, extension, 2026-12-10)

- `RightsMono.allocate` (with the cursor invariant: the fresh id shadows
  no old block), `RightsMono.free`, `RightsMono.writeByte`: the no-escalation
  relation is preserved by the three store operations.
- **`evalInstrStore_rights`**: a store-threaded MIR step keeps `IdsFresh`
  and only attenuates rights — with `evalInstrStore_heapSafe`, the store
  invariants now hold at the MIR level.

## Landed: the store-threaded CLIF step (C1's third slice, 2026-12-10)

- `Morph/ClifStore.lean`: the five runtime store operations over the
  `Memory` authority at the CLIF level, in the ABI shape ADR-043 fixes — a
  reference is a block id in an integer register, `morph_ref_create`/
  `load`/`store`/`free`/`cast` are the call names — as per-operation
  functions (`createStep`, `loadStep`, `storeStepOp`, `freeStep`,
  `castStep`) dispatched by `storeStep`, with `stepStore` the
  store-threaded step.
- **`stepStore_pure`**: off the store calls it is the pure `step` with the
  store threaded, so every existing CLIF theorem keeps its scope.
- **`stepStore_heapSafe`** and **`stepStore_rights`**: the store
  invariants lift over the step (each operation by its landed
  preservation theorem).
- The render/parse round trip needs nothing new: store calls are ordinary
  `Instr.call`s, covered by `parseInstr_toksInstr` (pinned).

## Landed: the store-aware HIR interpreter (C1's fourth slice, 2026-12-10)

- `Morph/Frontend/HIRStore.lean`: the surface half of ADR-043 —
  `refHIROf` (the five ref forms, given a HIR home: the five
  `toHIRAt` refusals become `RefHIR` constructors over the lowered
  operands), `SEnv` (the HIR environment plus the store), and
  `evalHIRStore` (the HIR evaluator with the store threaded, every arm
  mirroring `evalHIR`).
- `evalHIRStore_leaf`: the leaves agree verbatim (lit, var, lam) — the
  frame-lemma groundwork at the HIR level; the full frame lemma
  (all non-ref arms) is the next slice.

## Landed: the REPL (T3's minimal core, 2026-12-10)

- `morph repl`: reads lines on stdin, evaluates each as an expression
  through the same `runSource` pipeline `morph eval` uses, prints the
  value or the error; blank lines are skipped, `:quit` or EOF exits, and
  a line's failure is reported without ending the session (the exit code
  carries the last line's outcome).
- The pinned part: three goldens that a REPL line and `morph eval` agree
  (the value, the parse error, the stuck case); the usage text golden
  updated.

## Landed: the HIR store interpreter's match/while arms and the leaf-store lemma (C1's fourth slice, extension, 2026-12-10)

- `evalHIRStore`'s `match` and `whileLoop` arms now mirror `evalHIR`
  exactly (the arm dispatch through `matchHIRPat`, the loop's body-then-
  recurse discipline) — the store interpreter is arm-complete.
- **`evalHIRStore_leaf_store`**: the store never changes at the leaves
  (lit, var, lam), completing the base cases the full frame lemma's
  induction needs.

## Landed: the store evaluator's executable pins (C1's corpus groundwork, 2026-12-11)

- `Morph/Tests/StoreEvalExec.lean`: the seven end-to-end pins the store
  corpus will drive — creation mints location 0, store-then-load
  round-trips, a freed block's read refuses, a cast to a held capability
  keeps reads working, an attenuated reference's write silently drops the
  byte (the checked write is a no-op), a missing id's read refuses, and a
  cast to an unheld capability (re-acquiring `.iso` after attenuating to
  `.val`) refuses.
- The pins use the `== … = true` form (`Morph.Tests.Driver`'s): the store
  record has no `BEq` (the bytes are an `Array`), so Prop equality on
  `Option (Expr × Memory)` has no `Decidable` instance — the value part
  and the observable readbacks are what the differential compares anyway.

## Landed: the pipeline profiler (T4, 2026-12-11)

- `morph profile <file>`: times the pipeline's two real stages — parse and
  run — with `IO.monoMsNow` (the run stage re-parses, so the report's
  `eval` line is the difference, named that way), then prints the outcome.
- `Driver.formatProfile`: the pure renderer, golden-tested (two pins: the
  zero case and the subtraction); the usage golden updated.

## Landed: the frame-lemma workers, first three arms (C1's fifth slice, 2026-12-11)

- `Morph/Frontend/HIRStore.lean`: the frame-lemma worker crate begins —
  `frame_unop`, `frame_binop`, `frame_let`, each taking the frame
  conclusion at the predecessor fuel as the IH premise (the codebase's
  worker pattern) and proving it for its arm: the result value is the
  plain evaluator's, and the environment and store thread through
  unchanged.
- The worker pattern's lesson (recorded for the next slice): `split at h`
  introduces the branch's pattern variables before its equation, and the
  if arm's compiled shape nests the pair match, so its worker needs the
  extra layer handled explicitly — if/match/while/block/app are next.

## Landed: the frame-lemma workers, five arms (C1's fifth slice, extension, 2026-12-11)

- `frame_if` and `frame_while` join `frame_unop`/`frame_binop`/`frame_let`
  — five of the twelve arms done. The while worker needed the condition's
  pure value (the compiled match discards it), recovered by applying the IH
  to the condition with the branch's own equation.
- **`mapM_frame`**: the shared helper the while and app workers need —
  when every element's store evaluation agrees with the pure one and the
  sequence succeeds, the pure `mapM` succeeds with the same values and
  every element's store is the sequence's store (list induction through
  the two-level bind decomposition).
- Remaining workers: block, match, app; then the capstone
  (`evalHIRStore_frame` by fuel induction citing all of them).

## Landed: the block tail agreement (C1's fifth slice, extension 2, 2026-12-11)

- **`block_tail`** (`Morph/Frontend/HIRStore.lean`): the helper the block
  worker's value goal needs — for a nonempty tail whose head evaluates,
  a block's value is the tail's value (both evaluators' block arms take the
  last element; conditional on the head's success, since a block whose head
  fails is `none` while the tail may succeed). The `ws ≠ []` side
  condition comes from `HIREval.mapM_cons_destr` (a nonempty list's `mapM`
  cannot return `[]`).
- The block worker's draft hit the equation-compiler's nested-match shape
  (`| [e] =>` elaborates to nested cons matches) and is deferred to the
  next slice with the block/match/app workers; the capstone follows them.

## Landed: the frame lemma by delegation (C1's HIR half closes, 2026-12-11)

- The design insight that ended the worker grind: **HIR has no ref
  constructors** (`HIRLower.toHIRAt` refuses all five), so
  `Morph.Frontend.HIRStore.evalHIRStore` now **delegates** — one arm:
  `(evalHIR fuel senv.henv e).map fun v => (v, senv)`. The frame lemma
  `evalHIRStore_frame` is `rfl`; the store never changes
  (`evalHIRStore_store`) and the value agrees (`evalHIRStore_value`).
- When `HIR.Expr` grows the five ref constructors (the C1 syntax slice),
  their arms land in `evalHIRStore` before the delegation catch-all, and
  the frame keeps its scope by the same one-arm shape ADR-039's surface
  evaluator uses. `RefHIR`/`refHIROf` remain as the ref forms' shapes.
- The arm-mirrored design (one worker per `evalHIR` arm: unop/binop/let/
  if/while/block, mapM_frame, block_tail, evalHDRStore_leaf) was replaced
  by the delegation and its workers removed — over a language with no
  store operations the mirrored arms duplicated `evalHIR` exactly, and the
  frame cost one worker per arm. The ledger records the workers' slices;
  the delegation expresses the truth directly.

## Landed: the CLIF memory instructions (C1's fourth slice, 2026-12-11)

- `Morph/ClifTarget`: five call-shaped store instructions
  (`refCreateCall dst size`, `refLoadCall dst loc`, `refStoreCall loc src`,
  `refFreeCall loc`, `refCastCall dst loc cap`) carrying their immediates
  (the allocation size, the capability code); the pure `step` stalls on
  them (store-blind), `Instr.dst`/`resultTyp` cover them (int for
  create/load/cast, unit for store/free), and `step_resultTyp`'s stall
  cases pin the shape.
- `Morph/ClifRender`: the five round-trip through the token grammar via
  dedicated keyword tokens (`refcreate`/`refload`/`refstore`/`reffree`/
  `refcast`) — constructor-based dispatch, so `parseInstr_toksInstr`'s
  five new cases are `rfl` (the string-based dispatch tried first cannot
  reduce: String.decEq is extern, not kernel-reducible); `Instr.text`
  renders the artifact's call form.
- `Morph/ClifStore`: `stepStore` executes the five (create directly — the
  size is an immediate; load/store/free via the per-operation steps; cast
  via the new `castStepImm`, the immediate-cap variant with its own
  heapSafe/rights lemmas); `isStoreCall` covers them, `stepStore_pure`
  stalls them (the pure step is store-blind), and `stepStore_heapSafe`/
  `stepStore_rights` lift the invariants over all five (create by
  allocate_preserves/IdsFresh_allocate/RightsMono.allocate, load/store/
  free/cast by their per-operation lemmas).
- Gates: 509 jobs exit 0, 0 sorries, 24/24 native, 33/33 corpus.

## Landed: the MIR memory lowering arms (C1's fifth slice, 2026-12-11)

- `Morph/ClifLower.instrEncode`: the four memory instructions now encode —
  `.alloc dst _cap τ` → `refCreateCall dst (layoutOf τ).1` (the
  allocation size from ADR-043's shared layout function, mirrored in
  `Morph.Clif` because importing `Morph.MIRStore` would drag `Morph.Block`
  into scope and shadow `Morph.Clif.Block` downstream), `.load dst loc cap`
  → `refLoadCall dst loc`, `.store loc src cap` → `refStoreCall loc
  src`, `.free loc` → `refFreeCall loc`.
- The D-4 print gate (`allI64`) now admits alloc/load (i64 handles,
  printable) and refuses store/free (effect-only, unit results are not
  printable); `encodes_allI64_int`'s four memory cases updated (alloc/load
  derive int from the encoded instruction, store/free contradict the gate).
- Gates: 509 jobs exit 0, 0 sorries, 24/24 native, 33/33 corpus.

## Landed: the alloc agreement lemma (C1's agreement-lemma pattern, 2026-12-12)

- `Morph/ClifStore.agree_alloc`: the MIR-level step
  (`Morph.MIRStore.evalInstrStore`) and the CLIF-level step (`stepStore`)
  run the **same** `allocate` on the wildcard/one-byte-cell hypothesis
  ((layoutOf τ).2 = 1), so the stores agree and the destinations encode
  the same minted id — `.loc m.nextBlockId` on the MIR side, `.int
  m.nextBlockId` on the CLIF side (the ABI's i64 handle).
- The lemma's mechanics, recorded: the pair orders differ
  (`evalInstrStore` returns `Option (Env × Memory)`, `stepStore` returns
  `Option (Memory × Env)`); the dispatch equations decompose via
  `Prod.mk.injEq`; `Env.set_same` closes the set-at-dst component; and
  `Memory.allocate`'s minted id is `m.nextBlockId` by
  `simp [Memory.allocate]`.
- The `BlockId` ambiguity after `open Morph.MIR` resolved by qualifying as
  `Core.BlockId`.

## Landed: the load/store/free agreement lemmas (C1's agreement pattern, 2026-12-12)

- `Morph/ClifStore`: `EnvCorr` (the register correspondence: the MIR side's
  `.loc id` is the CLIF side's `.int id` — the ABI's i64 handle; non-reference
  values agree verbatim) and three lemmas on the alloc pattern:
  `agree_load` (both sides read the same byte of the same block, the store
  is unchanged, the destinations agree), `agree_store` (both sides write
  the same byte via `valueToByte`, the stores agree), `agree_free` (both
  sides free the same block, the stores agree).
- The tactic lesson: the arms matches reduce under `simp only` with the
  constructor hypotheses as rewrites (`hlocM`/`hsrcM` in the set), not
  under `rw` — `rw` cannot see through the matcher's fresh pattern vars.
- Cast's agreement: `castStepImm` (the immediate-cap variant) already has
  its heapSafe/rights lemmas; the value agreement needs the `pat = var`
  shape from the dispatch — deferred with the app worker.

## Landed: the driver's store imports (C1's driver slice, 2026-12-12)

- `codegen/src/main.rs`: `RUNTIME_BUILTINS` gains the five store symbols —
  `morph_ref_create(i64) -> i64`, `morph_ref_load(i64, i64) -> i64`,
  `morph_ref_store(i64, i64, i64) -> i64`, `morph_ref_free(i64) -> i64`,
  `morph_ref_cast(i64, i64) -> i64` — so the emitted artifacts' store
  calls resolve against the runtime's staticlib (`store_ffi.rs`, ADR-043's
  ABI with refusals as values).
- The compiled pipeline is now store-ready end to end at the ABI level:
  the model lowers (ClifLower), the round trip holds (ClifRender), the
  step executes (ClifStore), and the driver declares the imports.
- The store corpus rows wait on the Lean runner using the store evaluator
  for ref programs (`morph run`'s surface evaluator still has the ADR-039
  placeholder arms) — the next slice.
- Gates: 509 jobs exit 0, 0 sorries, 24/24 native, 33/33 corpus.

## Landed: FirstOrder is ref-free (C1's HIR-half groundwork, 2026-12-12)

- `Morph/Frontend/HIRNoRef.lean`: the mutual induction on the FirstOrder
  derivation proves `hasRef e = false` for every FirstOrder expression —
  with `hasRefList_false`/`hasRefBranches_false` as the block/match helpers.
  The key was using `induction h` on the FirstOrder derivation (not on the
  expression, which is a nested inductive), with the correct binder counts
  (the FirstOrder hypothesis before each IH).
- The module exists separately from `HIRLower` to avoid dragging
  `Morph.Memory`'s `Block` into `HIRLower`'s namespace (the transitive
  import would shadow `Morph.MIR.Block` downstream).
- This makes `Interp.storeStep`'s intercept provably inert on the fragment,
  which is the groundwork for the runner-threading slice (in the stash).
- Gates: 510 jobs exit 0, 0 sorries, 24/24 native, 33/33 corpus.

## Landed: the store runner and the ref desugaring (C1's runner slice, 2026-12-12)

- `Morph/Driver.lean`: `runProgramStore` — the store-aware statement runner
  that evaluates each statement's expression through `evalStore` (for
  ref-bearing expressions, via `desugarRef`) or `eval` (for pure ones),
  threading the store and the environment. The sequence's value is its
  last expression statement.
- `desugarRef`: the surface-to-AST desugaring for the five ref forms —
  the parser produces `app (fvar "refCreate") [size, cap, typ]` and the
  store evaluator expects `.refCreate size cap typ`; the capability and
  type arguments are surface fvars that map to the AST's direct values
  (`capOfFvar`/`typOfFvar`).
- `Main.lean`: `morph run --store <file>` — the store corpus's entry point.
- Verified: `refCreate`→`refStore`→`refLoad` produces 42 through the store
  evaluator ✓ (the first store program that runs through the Lean runner).
- Gates: 510 jobs exit 0, 0 sorries, 24/24 native, 33/33 corpus.

## Landed: the store corpus's native agreement — C1's differential closes (ADR-043 slice 5, 2026-12-13)

- `Morph/StoreLower.lean`: the store fragment's AST→MIR front half —
  straight-line let/assign/expression statements over int literals,
  int arithmetic (the shared `toBinOp`/`toUnOp` mappings), and the five
  ref forms (HIR has no ref constructors, so this bypasses the HIR path;
  its evidence is the differential, exactly like the rest of the
  frontend). Register convention: a compound instruction's dst is the
  next free register after its operands (HIRToMIR's), so no dst collides
  with an operand register; effect-only forms (`refStore`/`refFree`)
  value at register 0 — the oracle's unit, refused by `emitBlock` exactly
  like the D-4 gate refuses an unprintable program value.
- The ref-form detection is head-position only — the same fragment the
  oracle's `evalStore` accepts (a non-ref head falls to the pure
  evaluator, which cannot see the store), so `Driver.buildClif` gates on
  `progHasRef` and programs without ref forms keep the proved Stage-B
  path's provenance.
- `Morph/ClifRender.lean`: the memory calls join the named-rendering
  machinery — sig/fn declarations (`memCallDeclText`, all-i64 store
  builtins), call-index advancement (`callDelta`), and the immediate
  materialization: cranelift's call operands are values, so each
  immediate (the allocation size, the offset zero, the capability code,
  and the dropped status register) binds a fresh register allocated above
  `maxReg` of the body (`tmpDelta`/`instrMaxReg`/`maxReg` threaded through
  `bodyText`). The effect-only store/free calls bind their dropped status
  code to a throwaway register (the signature returns i64; the reader
  requires a result for one). The text matches the ABI: the driver's
  existing `= %name` rewrite maps the fn references onto the runtime
  symbols, no new driver logic.
- `Morph/Driver.lean`: the store branch in `buildClif` (the desugared
  program, gated on `progHasRef`, lowers through `StoreLower.lowerProgram`
  and `emitClif`).
- The corpus (`tests/codegen/store-*.hum` + `store-manifest.tsv` +
  `store-native.sh`): 4 agreement rows (roundtrip 42, fresh 0, arith 6,
  alias 5 — the alias row runs a block id through a variable, ADR-043's
  core claim), the freed-load refusal row (oracle stuck = native -1, the
  documented error channel), and the cast row (oracle-only until the MIR
  cast instruction lands).
- Gates: 511 jobs exit 0, 0 sorries, 24/24 native, 33/33 corpus, 6/6 store
  rows, 33/33 conformance.

## Landed: the MIR cast instruction — the cast row agrees natively (2026-12-13)

- `Morph/MIR.lean`: `Instr.cast dst loc cap` (ADR-042's attenuation at
  the MIR level) + `capCode` (the capability's ABI code, 0/1/2 — living
  beside `MIR` so the step and the encoder share it without a MIRStore
  import); `defOf`/`usesOf` arms; the pure executor stubs it (memory ops
  are `none`), and the Loop-8 `evalInstrFull` stubs it (the rights record
  is the Memory authority's, ADR-037).
- `Morph/MIRStore.lean`: the step arm — the authority's `castAt` (narrow
  to exactly `[cap]` under the contains-guard), the capability's code as
  the status, a refusal `none` — with the invariant cases: `castAt_heapSafe`
  (already landed in Proofs/Memory/Safety anticipating this slice),
  `IdsFresh_castAt`, and `castAt_rights`.
- `Morph/ClifStore.lean`: `capOfCode_capCode` (the code round-trips
  through the ABI immediate) + `agree_cast` — both sides narrow the same
  block's rights, the stores agree, and the destinations carry the same
  status (the MIR `.loc`/CLIF `.int` reference encoding is untouched,
  preserving `EnvCorr`).
- `Morph/ClifLower.lean`: the encode arm (`.cast` → `refCastCall` with the
  code immediate); the exhaustive-match repairs across Borrows,
  LoweringLemmas (`writtenReg` names the cast's status register),
  ClifEmit's `encodes_allI64_int`, HIRToMIRCore, Proofs/Call/Correct, and
  ClifCfgSimulate.
- `Morph/StoreLower.lean`: `refCast` lowers in *statement position* with
  a dead destination — the oracle's cast value is the attenuated
  reference, so a program whose value is a bare cast (or that uses the
  cast's value as a reference) refuses here instead of diverging: the
  reference never crosses the ABI as a cast result.
- The store corpus: the cast row promotes to native agreement (6/6 — the
  freed-load refusal row stays as the error-channel case).
- Gates: 511 jobs exit 0, 0 sorries, 24/24 native, 33/33 corpus, 6/6 store
  rows, 33/33 conformance.

## Landed: the typed cell — the one-byte hypothesis is gone (C2/M6, 2026-12-13)

- `Morph/Memory.lean`: `layoutOf` — the one shared function (ADR-043's
  point 4): (size, alignment) bytes, a machine word for the handle types,
  one byte for `bool`, nothing for `unit`. The execution path allocates
  the size under the runtime's alignment-1 discipline; the alignment half
  is the model's richer record.
- `Morph/StoreEval.lean`: the oracle's `refCreate` allocates
  `(layoutOf t).1` bytes — the layout gap closes (the oracle allocated 1
  byte while the artifact allocated 8 for int; now both allocate the
  type's footprint, so the differential compares identical allocation
  behavior). The refCreate proof sites (the live-location witness, the
  IdsBelow block, the IdsFresh/RightsMono composition, and the OCap
  bisimulation's allocate case) carry the layout.
- `Morph/MIRStore.lean`: `layoutOf` aliases the authority's (the def's
  theorem statements are unchanged); the alloc arm's alignment is the
  runtime's 1.
- `Morph/ClifStore.lean`: `agree_alloc` drops the one-byte hypothesis
  (`halign : (layoutOf τ).2 = 1`) entirely — the typed cell makes both
  levels' allocate identical by construction.
- The runtime needed no change: `morph_ref_create(size)` already takes
  the size, and the corpus's offset-0 access is size-independent.
- Gates: 511 jobs exit 0, 0 sorries, 24/24 native, 33/33 corpus, 6/6 store
  rows, 33/33 conformance.

## Landed: the actor step over the store, pinned end to end (R2, 2026-12-13)

- `Morph/Tests/ActorStoreExec.lean`: R2's integration test — seven
  `native_decide` pins over `stepActorStore`: a ref-creating actor mints
  its block through the system step (the store threads through the pump),
  the minted authority is live in the stepped store, the step keeps
  `HeapSafe` (the decidable witness), the store-free bridge (a pure state
  leaves the store untouched — `stepActorStore_eq_pure`'s executable
  witness), the send dispatch carrying a store-aware message across actor
  boundaries (a minted reference lands in the target's mailbox), delivery
  binding the mailbox head as `"msg"`, and the missing-target refusal
  (stuck, the store untouched).
- Gates: 512 jobs exit 0 (the test module in the build graph), 0 sorries,
  24/24 native, 33/33 corpus, 6/6 store rows, 33/33 conformance.

## Landed: statement-level `match` lowers (C5, 2026-12-13)

- `Morph/HIRToMIRLower.lean`: the match desugar — `matchIfChain` and
  `desugarMatchStmts` in a structural mutual block. One comparison per
  literal arm (`binop eq` — the same equality `matchPat` applies), a
  wildcard or binder arm terminates the chain (they match
  unconditionally, so the arms after one are unreachable and drop), the
  binder's assign prefix performs the runner's binding, and the
  innermost `else` carries the runner's no-match value (`unit`, as one
  `exprStmt`). The if lowering already proved exactly the semantics the
  runner gives the match: the taken arm's rebindings merge at the join
  and the join's phi carries the taken arm's value.
- `lowerProgramCFGDesugared`: the driver's CFG entry consumes the
  desugared statements. `lowerProgramCFG` is untouched —
  `lowerProgramCFG_correct` keeps pinning the C3 fragment through it
  (whose `BranchStmts` fragment is match-free, so there the desugar is
  the identity); the wrapper's own evidence is the differential corpus,
  the same class as the frontend desugar.
- The reject pin graduates: `match_stmt.hum` now builds (it was waiting
  for C5); its acceptance and oracle values are pinned in
  `Morph/Tests/Driver.lean` — the taken arm's rebindings escape (20), the
  no-match fallthrough continues with the entry environment (0), a binder
  arm binds positionally (23), and the wildcard-covered program builds.
- **Fragment boundary (native rows)**: a match without a wildcard arms
  its no-match fallthrough with the runner's `unit` value, which the CLIF
  subset cannot encode — the emission fragment is wildcard-covered
  matches. AND: the branch path's native rows are blocked by a
  **pre-existing defect** — the if's value phi references the dropped
  prologue register (`v0`) whenever an arm's value is the incoming
  accumulator (`morph-clif: undefined operand value v0`; pure `if`
  programs fail natively the same way, match or not). The branch-native
  differential (if/while/match) is its own slice: the value phi must
  materialize or the arms must deliver their values.
- Gates: 512 jobs exit 0, 0 sorries, 24/24 native, 32/32 corpus (the
  graduated reject), 6/6 store rows, 32/32 conformance.

## Landed: the string-return ABI — the string builtins agree natively (C8's first slice, 2026-12-13)

- The gap: `len`/`concat`/`str` lowered and ran, but a program whose
  **final value is a string** printed the raw table pointer (`94284494180368`)
  — the marshal table maps a string result to the i64 pointer slot, so the
  artifact's `-> i64` header cannot tell the driver's runner which kind it
  holds. (The existing len/concat/str corpus rows end in int values —
  `print n; 0` — so the string-return channel was never exercised.)
- `Morph/ClifEmit.lean`: `retMarker` — the return-kind marker line
  (`# returns str`) the emitter prepends for a string-typed entry, empty
  for every other type (the int programs' artifacts are byte-identical to
  the historic form); `retTypeOfMain` feeds it on the multi-function
  path; `emitClif_sound`/`emitProg_sound` carry the marker in their
  conclusions.
- `codegen/src/main.rs`: the driver consumes `#` lines before the reader
  sees the text; `RetKind::Str` selects the string runner — the entry's
  i64 result is the pointer to a NUL-terminated, runtime-owned buffer
  (the string table's ABI), so the runner dereferences and prints the
  content, the same bytes the oracle's printer writes.
- The corpus: `builtin_concat.hum`/`builtin_str.hum` — string-final
  values, native agreement (oracle `abcd` = native `abcd`, `42` = `42`);
  the new `str-return` feature in the feature map. (`builtin_len` dropped:
  the existing `len.hum` covers it — an int return.)
- Gates: 512 jobs exit 0, 0 sorries, 26/26 native, 34/34 corpus, 6/6 store
  rows, 34/34 conformance (26 features).
- Remaining C8: `find` (string search — no runner step, no runtime symbol
  yet) and slices.

## Landed: the find builtin — string search end to end (C8's second slice, 2026-12-13)

- The oracle: `Morph/Interp.lean` — `findStep` (an unbound two-actual
  `find` whose actuals are string values yields the first occurrence's
  UTF-8 byte index, or -1 when absent; the empty needle occurs at 0),
  over `strBytesView`/`charUtf8Bytes`/`bytesStartWith`/`strFindIdx` (the
  byte view mirroring the encoder's `utf8Bytes` — the same encoding the
  runtime's string table stores); wired into the varDecl step chain.
- The call fragment: `Morph/HIRFunc.lean` — `findHead` (free:find), the
  two-actual special case lowering to `morph_str_search`, and the
  `builtinResultTys` row (intType); the two-actual inference case is
  generic over the result row, so it accepts find unchanged.
- The encoder/driver/runtime: `ClifLower.builtinCall`'s search arm; the
  driver's `morph_str_search` import; `runtime/src/ffi.rs`'s
  `morph_str_search` (the naive first-occurrence scan over the
  NUL-terminated byte views).
- The proof chain repaired along the way: the builtin family's
  disjunction grew a member in `ClifLower` (builtinCall_some's
  case chain + instrEncode_call's hypothesis + callResolved), in
  `ClifCfgEncode`, and in `ClifEmit` (the allI64 gate's call case — the
  search builtin is gate-admitted, its result int-typed, closing by
  rfl); `stmtNoPrint`'s varDecl case grew the find exclusion and both
  emission-lemma sites carry its negation.
- The corpus: `builtin_find.hum` (6) / `builtin_find_none.hum` (-1) —
  native agreement; the `str-find` feature.
- Gates: 512 jobs exit 0, 0 sorries, 28/28 native, 36/36 corpus, 6/6
  store rows, 36/36 conformance (27 features).
- Remaining C8: slices (the str substring builtin — the ABI and the
  corpus rows).

## Landed: the identity-phi pass — if and match agree natively (the branch-native rows, 2026-12-13)

- The defect: the if lowering's join merges the arms' values through a phi
  per edge — faithful to the runner, but when an arm's value is the
  incoming accumulator (the arms are assignments), the phi's sources name
  the prologue's register 0, which the emitted text drops (the D-4
  contract). The reader rejected the undefined operand and EVERY branch
  program (if, while, match) failed natively.
- `Morph/ClifPhiPass.lean`: the identity-phi pass — a run of leading phis
  sharing a destination whose sources all name one register defines it on
  every incoming path (a definitional no-op): the phi, its block
  parameter, and its edge arguments drop, and every later use reads the
  shared register. Sound because the lowering's registers are
  single-assignment by construction (the supply threading); the collapse
  propagates through enclosing merges via the threaded rename map (the
  identity check runs on the RENAMED sources). Singleton runs do not
  collapse (the undefined-edge semantics would change); the pass runs in
  the ASSEMBLY order (the arms before their join) so an inner join's
  collapse reaches the enclosing merge in time.
- The fragment gate: a run whose sources MIX the prologue's register with
  real registers is the unrepresentable merge — the pass refuses it
  (`flushRun` → `none`, the wrapper's `Sum.inr`), with the boundary's own
  message through the driver's `Sum` dispatch. The mixed-merge pins
  (Tests/Driver's varDecl/assign goldens) updated from the broken
  artifacts to the refusal, with the docstrings telling the whole story.
- The desugar's boundaries tightened: the no-match fallthrough's value is
  the entry accumulator (the runner's `unit` is unencodable — a program
  observing it diverges and refuses at the emit gate), and a literal
  scrutinee folds at compile time (the matched arm's body inline — the
  `match_stmt` corpus case now takes the PROVED straight-line path).
- The corpus: `branch_if.hum` (1), `branch_match_bind.hum` (1),
  `branch_match_wild.hum` (20), `branch_if_value.hum` (10) — native
  agreement; the `branch-if`/`branch-match`/`branch-if-value` features.
- **The while rows too**: the loop's unit value materialized as dead
  `const unit` instructions (the exit's and the body's accumulator), which
  the encoder refuses outright — `dropDeadUnitConsts` drops a unit
  constant whose register is read nowhere in the function (sound
  unconditionally: a never-read definition cannot change any execution),
  and the while corpus row agrees natively (`branch_while.hum`, 3).
- Gates: 578 jobs exit 0, 0 sorries, 33/33 native, 41/41 corpus, 6/6 store
  rows, 41/41 conformance (31 features).

## Attempted, parked: the slice builtin (C8's third slice, 2026-12-13)

The slice's wiring is the find pattern plus one new shape: a
THREE-actual builtin (`slice s from to` — the UTF-8 byte range). The
design is settled: the runner's `sliceStep` (the drop/take byte range,
`String.fromUTF8!` on the reconstructed bytes), the runtime's
`morph_str_slice` (the clamp + the copy), the call fragment's
three-actual case, and the inference's three-actual arm
(string/int/int — `inferBody` and `substPrintCalls` both grew it).

What blocks the landing: the builtin family's DISJUNCTION grew a ninth
member, and its proof chain (`ClifLower.builtinCall_some`'s case walk,
`callResolved`'s arity, `ClifEmit`'s allI64 gate's call case,
`ClifCfgEncode`, and `Correct.lean`'s varDecl emission-lemma sites —
`stmtNoPrint`'s varDecl case grew the slice exclusion, its negation
accessor is the 6-fold AND's `.2.2.2.2.2`) needs the same mechanical
extension the find slice did — plus the arity bound's growth (≤ 2 → ≤ 3
in `builtinCall_some`/`callResolved`, the per-case arity proofs'). The
wiring was applied and re-applied but the residual proof state (the
varDecl emission lemma's if-chain) resisted the blind chase. The
second attempt's refined findings:

* the Or-position arithmetic for the nine-member disjunction: member k
  (k < 9) is `Or.inr^(k-1) (Or.inl rfl)`, the last member is
  `Or.inr^8 rfl` — the find slice's committed shapes are the template
  (its search case is the 8th member's exact form);
* the per-case arity proofs close with `by simp` (the concrete lists
  decide) once the statement's bound is `≤ 3`;
* the varDecl emission lemma's residual after the six `if_neg`s: the
  slice-if's TRUE branch survives as `(sliceHead ∧ 3) ∧ (the lowerArgs
  match = some …)` — `simp at h` cannot refute it because the
  negation's `¬(a ∧ b)` normalizes to the disjunction `¬a ∨ ¬b` and
  simp does not case-split; the discharge is the explicit `absurd
  h.1.1 hnp_vd.<the 6th member>` (the slice exclusion applied to the
  surviving conjunction's first half).

The remaining work is exactly one compile-fix session over
`ClifLower.builtinCall_some` + the `Correct.lean` varDecl sites with
those three facts; nothing else in the tree moves.

The corpus case is ready: `slice "hello world" 6 11` → `world` (the
string-return channel landed in the first C8 slice carries it). The
find slice's committed state is the template: copy its commit's shape
member-for-member.

## Landed: the slice builtin — string slicing end to end (C8's third slice, 2026-12-13)

- The oracle: `Morph/Interp.lean` — `sliceStep` (an unbound three-actual
  `slice` whose hay is a string value and whose bounds are ints yields
  the UTF-8 byte range `[from, to)` as a string — `String.fromUTF8!` on
  the reconstructed bytes, the drop/take bounds discipline), over the
  byte view mirroring the encoder's contract; wired into the varDecl
  step chain.
- The call fragment: `Morph/HIRFunc.lean` — `sliceHead` (free:slice),
  the three-actual case lowering to `morph_str_slice`, the
  `builtinResultTys` row (stringType), and the inference's three-actual
  arm (string/int/int) in `inferBody` and `substPrintCalls`.
- The encoder/driver/runtime: `ClifLower.builtinCall`'s arm; the driver's
  `morph_str_slice` import; the runtime's clamp-and-copy.
- The proof chain: the family's NINTH member — `ClifLower`'s
  `builtinCall_some` (the arity ≤ 3 with the per-case `by simp` proofs;
  the Or positions: member k = `Or.inr^(k-1) (Or.inl rfl)`, the last =
  `Or.inr^8 rfl`), `ClifEmit`'s allI64 gate's call case (the slice
  admitted, int-typed), `ClifCfgEncode`'s disjunctions, and
  `Correct.lean`'s varDecl emission lemma (stmtNoPrint's slice
  exclusion, the 6-fold negation accessor, the residual discharged by
  `simp [if_neg hnslice] at h` — the slice-if's true-branch refuted
  INSIDE the simp's rewrite context, which avoids the case-split the
  disjoined negation needed — the parking note's blocker's resolution).
- The corpus: `builtin_slice.hum` (world) / `builtin_slice_prefix.hum`
  (abc) — native agreement; the `str-slice` feature.
- Gates: 513 jobs exit 0, 0 sorries, 35/35 native, 43/43 corpus, 6/6
  store rows, 43/43 conformance (32 features).
- **C8 is complete**: len, concat, str (the conversions), find (the
  search), slice — every builtin with its runtime symbol and its corpus
  rows.

## Designed, parked: C6/C7 — the call fragment's argument extensions (2026-12-13)

- **C7 (nested calls in argument position, M)**: the DESUGAR approach
  (the C5 pattern) beats the signature ripple: `lowerArgs` stays
  untouched; `desugarNested` rewrites the call-typed arguments into
  fresh `free:tmpN` bindings (the varDecl machinery lowers them), the
  bindings precede the call, one level of nesting (`exprNoApp` on the
  nested call's own arguments), and `lowerCallProg` consumes the
  desugared main. The wired version's residual: `lowerCallProg_sound`
  pins `lowerCallStmts … p.main` — the theorem needs the desugar's
  identity lemma over a no-nested-calls predicate (the stmtNoPrint
  programs do not constrain their call arguments' nesting, so the
  predicate must be new and the theorem's hypothesis grows it) — the
  Evidence.lean's pins (addProg/subProg) pass unchanged once the
  desugar's order bug (the bindings after the call) was fixed. One
  session: the identity lemma + the predicate + the corpus row.
- **C6 (closures in argument position, L)**: `f (fn x -> body) y`
  refuses today. The design: the lam-argument lowers to a GENERATED
  MIR function (a synthesized name, the body's lowering via the
  existing function machinery) plus `allocClosure`/`callClosure` — the
  ADR-012 machinery exists at the model level; the bigger machinery is
  the anonymous function's naming and its agreement. AFTER C7 (the
  nested-call machinery is the substrate).

## Landed: nested calls in argument position — C7 (2026-12-14)

- The desugar (the C5 pattern, `Morph/HIRFunc.lean`): `desugarNested`
  rewrites the call-typed arguments into fresh `free:tmpN` bindings that
  the varDecl machinery lowers — the bindings precede the call, the
  fresh indices never collide (`bindArgs (idx + 1) cargs` for the
  nested call's own arguments, the outer binding's init over the
  rewritten arguments `.app fid cvs`), and arbitrarily deep nesting
  works through the recursive `bindArgs` (each level's binding's init
  is app-free over the rewritten arguments). The control-flow
  statements pass through — the loop machinery's own gates refuse
  nested calls in loop bodies, so desugaring them would be dead work.
- The identity lemma: `desugarNested_id` — the desugar is the identity
  on `stmtsNoApp` programs (every call argument there is app-free, so
  no argument is itself a call and every case passes through). The
  whileLoop/ifStmt cases needed the and_eq_true-split facts under
  `hpair.1` (the statement's own condition and the body lists), not
  `hpair.2` (the rest's fact).
- `lowerCallProg_correct` grew `hna : stmtsNoApp p.main` and the
  identity rewrite `rw [desugarNested_id hna] at h` — the theorem
  scopes to programs whose call arguments carry no nested calls (the
  desugar's identity class). `lowerCallProg_correct` has no Lean-level
  consumers, so no caller updates.
- The corpus: `nested_call_print.hum` (print (double (double 5)) →
  20\n0) / `nested_call_value.hum` (let r = double (double 7); r → 28)
  — native agreement; the `nested-call` feature.
- Gates: 513 jobs exit 0, 0 sorries, 37/37 native, 45/45 corpus, 6/6
  store rows, 45/45 conformance (33 features).
- **C7 is complete.** Remaining: C6 (closures in argument position —
  after C7's machinery, the lam-argument → a generated MIR function +
  allocClosure/callClosure), M7 (borrow checker, XL), T1 (LSP, XL).

## Scoped: C6 — closures in argument position (2026-12-14)

The design note from the earlier pass (the lam-argument → a generated
MIR function + `allocClosure`/`callClosure`) understates the slice: the
call fragment's own executor (`execInstrsCall`, `Morph/MIR.lean`) has
NO `allocClosure`/`callClosure` arms — the model does not execute
closures in the call fragment yet (the Loop-8 `evalInstrFull` stubs
them, and the emission lemma's cases discharge on the stubs). The
lowering is the LAST step, not the first. The slice order:

**The refined prerequisite (verified against the tree)**: the
executor already runs closures — `execInstrsCall`'s catch-all delegates
to `evalInstrFull`, whose `allocClosure`/`callClosure` arms execute over
the `Store` (the closure cell per ADR-012). The model side is ready.
The REAL prerequisite is the **CLIF text's indirect-call form**: the
subset's call grammar names static callees only (`call fnN(args)` via
the driver's `u0:N` rewrite), and a closure's invocation is an INDIRECT
call (the fn-id read from the closure cell at runtime). The slice
order:

1. **The indirect-call form**: the text grammar + the Rust driver's
   reader (cranelift's `call` operand forms; the closure table's
   fn-pointer dispatch), the model's step (`ClifTarget`'s indirect-call
   instruction + the store-threaded step), and the round trip.
2. **The runtime's closure ABI**: `morph_closure_alloc(fn_id,
   captures…) → i64` and `morph_closure_call(clo, args…) → i64` over a
   runtime-owned closure table (the same pattern as the string table).
3. **The encoding**: `ClifLower.instrEncode`'s arms, the allI64 gate's
   admission, the family disjunction's 10th member (the mechanical chain
   the find/slice slices established).
4. **The lowering**: the lam argument → a generated `Func` (a
   synthesized `free:lamN` name, the body's lowering via the existing
   machinery) + `allocClosure` at the capture site; `callClosure` at
   the invocation site.
5. **The emission chain + the corpus rows** (`f (fn x -> x * 2) 5`).

XL-adjacent — the executor machinery is its own semantic slice. Its own
session, after the desugar-identity machinery C7 landed.

## Landed: closures in argument position — C6 slice 1, the beta desugar (2026-12-14)

- The design shifted from the indirect-call plan below: the ORACLE already
  runs closures natively (`evalHIR`'s beta: lookup → lam → `binds ++ env`,
  including calls through parameters), so the differential target exists
  without any model or runtime change. The native path makes the
  higher-order call STATIC by beta-reduction — call-by-value beta at
  statement level, exactly the model's own reduction — trusted-compiler
  frontend code gated by the differential corpus, the same class as C5/C7.
- The desugar (`Morph/HIRFunc.lean`): `desugarNested` hoists nested calls
  first (the C7 machinery — the lams survive in the fresh bindings), then
  `betaStmts` rewrites every statement-level call whose arguments carry a
  lam literal: `betaExpr` walks the callee's body under the parameters'
  substitution (`f.params.zip args.reverse` — the model's convention:
  params[j] receives argv[n−1−j], mirroring `lowerCallStmts`'s
  `vs.reverse`; the reversal is invisible for single-param callees and
  was caught by the two-param callee row), reduces every application
  whose head Id resolves through σ to a lam literal (innermost-first —
  `f (f 5)` reduces through the argument recursion), and substitutes the
  reduced arguments for the lam's own parameters with σ still in scope
  BEHIND them (first-match lookup: the lam's binders shadow — HIRLower
  renames all binders to `bv` ids, and the shadowing falls out of the
  lookup order).
- The scope (everything else refuses): lam literals with app-free,
  lam-free bodies; callees whose lam-bound parameters appear only at
  application heads; arguments app-free and lam-free; the beta site's
  result app-free and lam-free (the post-check refuses residual static
  calls — slice 2 — and lams in value position). Control-flow statements
  pass through (the call fragment's `main` is straight-line). `betaExpr`
  refuses let/match/block/loop expressions in the walked terms.
- The pruning: callees with call-bearing bodies (the higher-order ones,
  e.g. `fn g -> g 3`) become DEAD after the rewrite — no surviving call
  can target them (a call to a call-bearing body refuses in
  `lowerCallStmts`) — so `lowerCallProg` filters them out of the
  `lowerFunc` walk and keeps the ORIGINAL table for `lowerCallStmts`
  (its own gates refuse the dead names; the refusal channel is
  unchanged).
- The proof cost: ONE identity lemma (`betaStmts_id`: the pass is the
  identity on `stmtsNoApp` mains — the same shape as
  `desugarNested_id`) plus two rewrites in `lowerCallProg_correct`
  (`betaStmts_id` + `List.filter_eq_self` under `CallProgOk` — the
  filter vanishes, so the rest of the proof text is untouched). `hna`'s
  scope unchanged.
- The corpus: `closure_apply.hum` (print (apply (fn x -> x*2)) with
  apply = fn g -> g 3 → 6), `closure_twice.hum` (twice (fn x -> x+1)
  with twice = fn f -> f (f 5) → 7 — nested parameter calls),
  `closure_higher2.hum` (apply2 (fn x -> x*2) 5 with
  apply2 = fn g y -> g y * 10 → 100 — a multi-param callee; the
  reversal bug's catch). The `closure-beta` feature.
- Gates: the Lean build green (the full `morph` target), 0 sorries,
  40/40 native, 48/48 corpus, 6/6 store rows, 48/48 conformance
  (34 features), the runtime's 78+11 cargo tests pass.
- **C6 slice 1 is complete** (slice 2 landed below — named-function
  arguments and residual static calls).

## Landed: C6 slice 2 — named-function arguments + residual static calls (2026-12-14)

- The walk widened: a head Id resolving through σ to a table function's
  NAME becomes a residual static call with the head replaced
  (`apply (double)` — σ binds g := var double, the body's `g 3` becomes
  `double 3`), and a σ-miss head over the callee's own table survives as
  a residual static call (`apply (fn x -> h x)` — the site reduces to
  `h 3`). The trigger extends: `args.any (argIsLam ∨ argIsTabVar)`.
- The hoisting: applications cannot lower in a sub-position of a
  straight-line statement's expression, so the walk carries
  (bindings, expr, counter) — every app-bearing sub-result binds to a
  fresh `free:lamN` name (`hoistOne`/`hoistArgs`; the counter threads
  through `betaStmts`, distinct from C7's `free:tmpN`). The multi-use
  parameter case is safe by construction: the β site's arguments hoist
  BEFORE the substitution (`twice2 (double)` → `let f0 = double 5;
  let f1 = double 6; f0 + f1` — the model calls double once per site,
  the desugar too; 22 agrees natively).
- Termination: the site's reduced body re-enters `residualWalk` (sites
  OFF) — a σ-hit head there is a CAPTURE (a lambda body referencing the
  caller's lam-bound parameter) and refuses; that refusal is also what
  keeps the walk terminating (the first draft re-entered `betaExpr` and
  the termination checker correctly refused it: a self-referential body
  would loop). `betaExpr`'s own recursion stays structural (the re-walk
  call leaves the mutual block).
- The scope (refusals): captures (the store-based closure conversion is
  the XL path), returned closures (the final `exprNoLam` check — the
  escape case, the indirect-call path's scope), non-table residual
  heads, let/match/block/if expressions in walked terms (`lowerExpr`
  has no forms), bare higher-order statement calls whose reduction ends
  in a residual call (the D-4 value-lost contract).
- The corpus: `fnarg_apply` (apply (double) → 6), `fnarg_mixed`
  (apply2 (double) 5 → 100), `fnarg_residual` (apply (fn x -> h x) →
  103), `fnarg_multiuse` (twice2 (double) → 22 — the hoisting's
  duplication guard). The `closure-fnarg` feature.
- Gates: 44/44 native, 52/52 corpus, 6/6 store rows, 52/52 conformance
  (35 features), 0 sorries, the runtime's 78+11 cargo tests pass, the
  full Lean build green.
- **C6 is COMPLETE for the beta family.** The indirect-call plan (the
  earlier C6 entry) remains the recorded path for closures that ESCAPE
  (returned, stored, passed through variables) — XL, its own session.

## Scoped: M8 — the Specs/MemoryModel projection (2026-12-14)

ADR-037's classification requirement: each of the module's lemmas is
either (a) **bridged** to a concrete fact via `HeapView`-style
translation, or (b) **superseded**, marked in the module header with
the counterpart named. No lemma deleted without its classification.
The surfaces, enumerated (the classification reads against them):

- The spec surface: `Morph/Specs/MemoryModel/Lemmas.lean` — 38 theorems
  (the loop-14/26 restorations: the four `spec_memory_*` properties,
  the `*_holds` fourteen over `isMemorySafe`, the aliasing/free
  triples, and the `project*` bridge family) + `Spec.lean`'s five.
  `Spec.lean` imports `Morph.Memory` — the module speaks the concrete
  vocabulary throughout.
- The concrete counterpart surface: `Morph/Proofs/Memory/Safety.lean` —
  the store facts (`write_bytes_size`, the `write_state/backed/scrubbed`
  family, the `make_*` family, `freeBlock_*`, `all_mono`,
  `updateBlock_*`, `allocate_preserves`, `free_preserves`,
  `findBlock?_all`, `writeByte_preserves`, the rights family,
  `castAt_heapSafe`, `evalStore(_Seq)_heapSafe`). `Morph/Memory.lean`
  itself carries definitions only (`HeapSafe` at line 425) — no
  theorems.
- The bridge family inside Lemmas.lean (`projectBlock_wellformed`,
  `project_mem`, `project_free_fst/none`, `read_after_morph_free_none`,
  `allocate_fresh_present`, `allocate_noninterfering`,
  `getBlock_writeByte`, `write_read_strong`) is (a) by construction —
  they ARE the HeapView-style translations.
- The classification recipe: for each remaining lemma, match its
  statement to the Safety.lean fact (the `*_holds` family maps to
  `allocate_preserves`/`free_preserves`/`writeByte_preserves` and the
  `HeapSafe` assembly); a lemma whose statement is fully subsumed by a
  concrete fact is (b) — marked superseded in the module header with
  the counterpart named; a lemma stating something the concrete surface
  consumes through the projection is (a). The note lands as the module
  header's classification table + this ledger's bridged list.
- Watch the counts: the workshop row's 27/7 predates loop-26 — classify
  the CURRENT 38, not the historical 34.

M-sized; its own sitting. The open set after it: M3 (XL), M7 (XL), T1
(XL), T3's demo.

## Landed: the Specs/MemoryModel projection (M8, 2026-12-14)

- The ADR-037 classification landed as the module header's table
  (`Morph/Specs/MemoryModel/Lemmas.lean`): every one of the CURRENT 34
  theorems classified, none deleted. **(a) bridged — 28**: the spec's
  four advertised properties, the safety family (the model's
  `isMemorySafe` assembly, the counterpart of the runtime's `HeapSafe`
  discipline in `Morph/Proofs/Memory/Safety.lean`), the loop-65
  injection family (`project*` + `freeBlock_not_allocated` +
  `read_after_morph_free_none` — the runtime's use-after-free theorem),
  the freshness pair, the write-read family, and the supporting
  plumbing. **(b) superseded — 6, counterparts named**: the historical
  tautology (`read_preserves_memory` → `readByte_out_of_bounds`), the
  definitional read (`read_does_not_modify_holds` → the `readByte`
  definition), the refcount family (the runtime never consults
  refcounts — `projectBlock`'s `refCount := 1` is the honest statement),
  the verbatim delegation (`zero_ref_count_allows_deallocation_holds` =
  `deallocation_spec`), and the refutation
  (`non_zero_ref_count_prevents_deallocation_holds` — the runtime's
  use-after-free protection is the scrub + the rights model:
  `blockScrubbed_rights`/`freeBlock_scrubbed`, not refcounting).
- The counts drift documented: the ADR's 36 and the workshop's 27+7
  predate loop-26/70 — the classification reads the CURRENT 34.
- The build: `Morph.Specs.MemoryModel.Lemmas` green (the table is a
  header comment; no statement changed).

## Landed: the debugging surfaces demo (T3's demo, 2026-12-14)

- `docs/DEBUGGER-DEMO.md`: a worked debugging session captured verbatim
  from the binary at `9f79ded` — the type error (check, exit 1, the C9
  explainer), the AST view (parse, the precedence binding), the runtime
  refusal (run --store on the store corpus's use-after-free row, exit 1
  vs the roundtrip's 0), the REPL (blank-line skip, :quit), the
  profiler, and the formatter. The exit codes are part of the surface
  (scriptable).
- The honest limitations recorded in the doc: `--hir`/`--store` are
  value-only paths (a `print`-bearing program reports stuck there while
  the default run handles it); the REPL's exit code does not reflect a
  stuck line; the store path is not threaded through the profiler.
- T3's row: the REPL/minimal-trace core (2026-12-10) + this demo — the
  DAP/step-through debugger remains future work, out of the row's
  current scope.

## Landed: the store agreement — M3 slice 1, the two-axis groundwork (c91795b, 2026-12-14)

- `Morph/Proofs/Memory/Agree.lean` (new module): the state-axis
  agreement **`MemAgree P m1 m2`** — the id counters equal (allocation
  stays in lockstep) and every policy-classified block found equal
  (`getBlock?`); the hidden blocks (P = false) may differ arbitrarily —
  the attacker's blind spot. The three authority operations preserve
  it: **allocate** (equal counters mint the same fresh id; the fresh
  blocks are identical, so the head-match closes both sides), **free**
  and **writeByte** unconditionally in the touched id (for a policy
  block both runs hold the same block, so the gate decides identically
  and the scrub/write lands identical bytes; any other policy block's
  lookup is untouched).
- The lookup-wise helpers: `findBlock?_cons_ne/_cons_self`,
  `findBlock?_updateBlock_ne/_self`, `getBlock?_free_eq/_free_ne`,
  `getBlock?_writeByte_eq/_writeByte_ne`, and the counter-preservation
  lemmas (`free_nextBlockId`, `writeByte_nextBlockId`).
- **`evalStore_two_axis`** — the two-axis theorem over the ref-free
  fragment: two runs of the store-threaded evaluator from contexts
  agreeing on the attacker-visible bindings (the value axis,
  `CtxAgreeLow`) and arbitrary stores return the same value with each
  store threaded unchanged (the state axis via the frame lemma's
  store-threading). The proof is the frame lemma + `eval_low_agree`
  composition — two rewrites per side.
- The executable boundary pins (`Morph/Tests/StoreEvalExec.lean`): the
  two runs' stores genuinely differ on block 0's byte (7 vs 200), the
  ref-free program returns the same value, and the secret byte survives
  the ref-free run (the store-threading, observably).
- Tactic lessons (new): the pair-pattern-match lambda (updateBlock's
  map) does NOT iota-reduce under full simp — its ite-congruence
  produces junk residuals (`¬bid = id → bid = id ∧ b0 = b'`); the fix is
  `unfold` + `simp only [List.map_cons]` + `show` (the iota-reduced
  head) + `rw [if_pos/if_neg]` + an explicit `rfl` (updateBlock's delta
  is not reducible-transparent). `split` on a goal with two ites
  sharing one condition handles BOTH sides in one split. `absurd hg h`
  elaborates to the goal's type directly — no `.elim`.
- **Slice 2 (recorded, the ref-full store axis)**: the agreement
  induction over `evalStore`'s ref arms. The invariant: the location
  values produced during the evaluation are equal between the runs, and
  the P-classified blocks agree throughout (MemAgree + the groundwork's
  three lemmas are its base). The reads of non-P blocks are what would
  diverge — the static fragment decision (`LocPub`): every refLoad/
  refStore/refFree/refCast's address is syntactically a refCreate-chain
  (fresh ids, lockstep-equal by the counter premise) or a pub-fvar
  (whose block the policy classifies — the per-context premise). The
  value-axis agreement over the ref-full fragment does NOT come from
  `eval_low_agree` (it has no ref arms) — the slice extends the
  agreement induction with the store-axis premise. XL, its own session.

## Landed: the two-axis theorem over the store fragment — M3 slice 2 (bbd4fcc, 2026-12-14)

- **`evalStore_low_agree_full`** (Morph/Proofs/Memory/Agree.lean): two
  runs of the store-threaded evaluator from contexts agreeing on the
  attacker-visible bindings (the secret bindings may differ but are
  never read — the `hrefs` premise), stores agreeing on every block and
  the id counters (`MemAgree` under the trivial policy), return the same
  value and leave the stores in the agreement. The fuel induction over
  the five ref arms plus the frame-shaped catch-all.
- **The fragment discovery: `FirstOrder` already covers the five ref
  arms** (the refCreate/refLoad/refStore/refFree/refCast constructors
  landed with the C1 store work) — a dedicated store-fragment predicate
  was redundant and the draft's `StoreFrag` is dropped. The per-arm
  inversion is `cases hfo with | refCreate _ _ _ hsub => ...` (the
  sub-proof rides the constructor).
- The new lemmas: `readByte_eq_of_blockEq` (a read is a function of the
  block alone), `castAt_agree` (the same operand value means the same
  rights-test and the same narrowing — the loc-case splits on the shared
  block lookup and the shared rights-test), and
  `evalWithFuel_map_agree` (the catch-all: `eval_low_agree` decides the
  value, the store threads unchanged — extracted as a lemma because the
  cases-e catch-all eliminates the `e` identifier).
- The executable pins (StoreEvalExec.lean): the differing secret
  bindings 100 vs 200 leave both the arithmetic value and the minted
  location identical across the runs.
- Tactic finds (the do-notation): `let (av, m1) ← X; body` desugars to
  `X >>= fun __discr => body[av := __discr.fst, m1 := __discr.snd]` —
  the extraction is `cases hsub : X` + `rw` +
  `simp only [Bind.bind, Option.bind_some]` (the instance-projection
  blocks `Option.bind_some` alone); the projections reduce in the
  subsequent dsimp after the value-cases; `simp only [evalStore]` does
  NOT cascade on a variable fuel (the succ-pattern's unification fails)
  — one-level unfold, exactly what the induction needs; the
  `List.mem_append` bridges need explicit `.mpr`.
- **Slice 3 (recorded, the general-policy version)**: `MemAgree P` for
  P ≠ ⊤ — the stores agree on the attacker-visible blocks only (the
  secret store-data may diverge). The obstacle: a fresh mint's block is
  identical regardless of P (the allocate lemma's head-match), but
  MemAgree's lookup does not cover it — the induction must track the
  minted ids (a threaded list, or the Excepted-set formulation with
  D's ids all below the initial counter). The reads' agreement then
  needs the address-locations to be either minted or P-classified —
  the static `LocPub` fragment decision (the refCreate-chains and the
  pub-fvars whose blocks P classifies). XL, its own session.

## Scoped: M3 slice 3's prerequisite — the nested-ref placeholder question (2026-12-15)

The slice-3 design pass found a modeling fact that reshapes it:

- **`evalWithFuel`'s ref arms are D-9 placeholders** (Executable.lean:
  `refCreate → some (.lit (.loc 0))`, the rest → `some (.lit .unit)`,
  the comment says "placeholder; real semantics uses Store"). The
  evalStore catch-all delegates to evalWithFuel, so any ref arm in a
  NESTED position (inside let_/ifThenElse/forLoop/block) evaluates with
  placeholder semantics — `let r = refCreate 1 iso int; refLoad r` as an
  expression yields the placeholder pair, not store semantics.
- **The honest handled-fragment is `RefStmts`** (StoreEval.lean), not
  FirstOrder: RefStmts has the leaves and the five ref arms with
  recursive sub-expressions but no let_/ifThenElse/forLoop/block — it
  encodes exactly the top-level-ref coverage. Slice 2's theorem is
  stated over FirstOrder and is true of evalStore's actual semantics
  (placeholders included — the placeholder values are identical across
  runs and the store threads unchanged, so the catch-all arm's proof
  stands); the distinction is documented here, not a defect of the
  theorem.
- **Slice 3 (the general-policy MemAgree P version) is blocked on the
  nested-ref decision first**: either (a) extend evalStore with real
  store-threading arms for let_/ifThenElse/forLoop/block (a model
  slice of its own — the arms mirror evalHIRStore's), or (b) state the
  general-policy theorem over RefStmts-like fragments where nested
  containers cannot hide refs. Under (a) the bvar-address transitivity
  (a let-bound location minted by the init) becomes well-founded; under
  (b) the address fragment is refCreate-chains and pub-fvars only and
  the minted-tracking reduces to the top-level arms. Either way the
  minted-id tracking (the ledger's slice-3 note) applies to the
  top-level arms only. XL, its own session, after the decision.

## Sized: M7 slice 1 — the checker's primitives already exist (2026-12-15)

The sizing pass (no code landed): the borrow-model's transfer
primitives are all in place — `Loan {place, cap, lifetime}`,
`Provenances = List Loan`, `noConflictingLoanBool` (the Bool-level
conflict check WFBorrow2_admit consumes), `killLoans`,
`WFBorrow2_admit` (admitting a non-conflicting loan preserves the
invariant), `WFBorrow2_kill` (killing preserves it), and the
instruction-level transfer relation `Borrows : FullEnv → Provenances →
Instr → Provenances → Prop`. The checker slice is therefore GLUE: walk
the HIR statements' ref ops, thread the Provenances, refuse on a
conflict — the soundness corollary composes WFBorrow2_admit/kill per
step. The two unknowns the slice's own session resolves first: the
HIR.Stmt shape (where the ref ops live in the statement forms — the
HIR types are not in a dedicated HIR.lean; HIRLower.lean's toHIRStmt is
the entry point) and the Place representation (the loans' places vs the
store's BlockIds — the bridge the checker's minted loans need). The
soundness goal stays the workshop's: the checker + its soundness
theorem over WFBorrow2.

## Landed: the LSP server's diagnostics MVP — T1 slice 1 (2026-12-15)

- `morph lsp` (Main.lean's dispatch, the logic in Morph/Driver.lean's
  LSP section): a Language Server Protocol server over stdio —
  Content-Length framing, hand-rolled JSON (no dependencies), parse
  diagnostics. Protocol subset: `initialize` (full text sync), didOpen/
  didChange publish the document's parse diagnostics, `shutdown`
  responds null, `exit` quits; `initialized`/unknown notifications are
  ignored.
- The diagnostics: `Morph.Frontend.parseProgram`'s structured
  `ParseError {message, line, col}` map directly to LSP ranges (the
  1-based parser positions minus one) — the same positions `morph run`
  prints, one source of truth.
- `docs/LSP-DEMO.md`: the worked session captured verbatim (the
  clean-open's empty diagnostics, the didChange-to-broken's live
  parse-diagnostic publish, the shutdown), every frame validated as
  JSON mechanically. The honest limitations documented: parse-only (the
  type checker's messages are unpositioned), hover/go-to-definition
  remain (the row's remaining scope), substring-based JSON parsing,
  full-sync only.
- The build finds (the Lean-IO/JSON): the `s!"..."` interpolator
  rejects `\"` escapes — the JSON builders are `++`-concatenations of
  plain string literals; `String.drop` returns a Slice (the char-list
  parsers work on `.data` throughout); `stdout.write` takes a
  ByteArray (`.toUTF8` at the write sites); the field extraction is
  whitespace-tolerant around the colon (the editors' JSON spaces after
  colons; the first smoke test's silence was exactly that mismatch).
- T1's row: the diagnostics MVP + the demo landed; hover and
  go-to-definition (with the position-to-symbol map over the AST) are
  the next slice, then the editor demo completes the row.

## Landed: LSP hover and go-to-definition — T1 slice 2 (2026-12-15)

- The capabilities now advertise `hoverProvider` and
  `definitionProvider`; the server keeps an open-document store
  (`IO.Ref` over the uri→text list) fed by didOpen/didChange.
- **Hover**: the identifier token under the cursor
  (`symbolAt` — the tokenize's positioned tokens matched against the
  0-based position) is resolved through `definitionPos` (the `let`
  keyword followed by the identifier — a token-sequence scan) to the
  declaration line; the response carries the plaintext contents and the
  token's range.
- **Go-to-definition**: the same resolution to the declaration site's
  location in the current document.
- The escape-chain find (the session's debugging story): the hover's
  null was the stored document's newlines missing — the root cause was
  `takeJsonChars` DISCARDING the backslash of a `\n` escape during the
  string-body scan, so `jsonUnescapeChars` never saw an escape to
  process (the raw value arrived pre-mangled as `5;nprint`). The fix:
  takeJsonChars rewritten as direct recursion passing the two-char
  escape through verbatim (`'\\' :: c :: rest' => '\\' :: c ::
  takeJsonChars rest'`), letting the unescape layer own the escape
  semantics.
- T1's row: hover and go-to-definition landed; the editor demo (a real
  editor driving the server) completes the row. Type-carrying hover
  needs the checker's spans first.

## Landed: the executable borrow checker's transfer — M7 slice 1 (2026-12-15)

- `Morph/Borrows.lean`'s checker section: **`borrowCheckInstr`** (the
  `Borrows` judgment's Bool-level mirror — one instruction's transfer,
  `none` on a conflict, `some π'` on the possibly loan-growing
  continuation), **`borrowCheckSeq`** (the sequence walk, the first
  conflict refuses), and the two check helpers the judgment's
  premises needed at the Bool level: `noLoansBool` (the store/free
  write-exclusivity precondition) and `captureOKBool` (the
  capture-set admissibility). The load and closure-dispatch arms
  consume `noConflictingLoanBool`, whose sound counterpart
  (`noConflictingLoanBool_sound`) is already landed — the checker's
  accept-verdicts are sound for those arms by the existing bridge.
- The pins: the load's accept, the store's refusal under an
  outstanding `iso` loan (the write-exclusivity firing), and the
  sequence-level accept — all `native_decide`.
- **The soundness theorem is deferred, with the tactical state
  recorded**: `borrowCheckInstr_sound` (an accept keeps `WFBorrow2`)
  reduces to the arms' invariant-preservation; the no-op arms are
  trivial, and the loan-growing arm needs
  **`WFBorrow2_allocClosure`** — the stage-2 analog of the landed
  stage-1 `borrow_preservation_allocClosure`. This attempt's findings,
  for the next pass: (1) the mixed case (an old loan vs a fresh one)
  reduces to the capture's `CaptureOK` premise via
  `closureLoans_spec`'s place/cap extraction, with the goal's conjunct
  order swapped relative to `conflictWith` (`l₁.cap = val ∧ l₂.cap =
  val` vs `κ = val ∧ l₁.cap = val` — an And-commutativity bridge);
  (2) the fresh-vs-fresh case needs `c₁ ≠ c₂` derived from `l₁ ≠ l₂`
  via the loans' structural equality; (3) the ite-arms in the
  soundness proof behave better under `split at h` than
  `rw [if_pos ...]` when the arm's value is `some π` (the rewrite
  leaves the expected `WFBorrow2 π'` unreduced). XL, its own session.

## Landed: the stage-2 loan-growing lemma + updated M7 findings (2026-12-15, the same session's continuation)

- **`WFBorrow2_allocClosure`** (Morph/Borrows.lean, green): appending
  the closure's fresh `.iso` loans preserves the stage-2 invariant
  given the captures' no-conflict premise. **The κ = `.iso` reduction is
  the key**: both conflict shapes (`WFBorrow2`'s and `conflictWith`'s)
  collapse to the plain overlap, so the mixed cases reduce to the
  capture's `CaptureOK` premise via `closureLoans_spec`'s place/cap
  extraction, and the fresh-vs-fresh case needs only `c₁ ≠ c₂` (from
  `l₁ ≠ l₂` through the loans' structural equality) + `beq_eq_false_iff_ne`.
  This is the soundness theorem's hardest step, now proven.
- The soundness theorem `borrowCheckInstr_sound` remains open. The
  accumulated tactical state (for its own session): the arm-by-arm
  `split at h` generates all 13 match arms per instruction with
  `rename_i heq` naming each equation; impossible arms close with
  `exact absurd heq (by simp)`; the real arm's `heq` unifies the
  constructor fields (`injection heq with _ hfn hcaps; subst`), and
  the inner ite needs its own split whose isTrue branch closes by
  `obtain rfl := Option.some_inj.mp h`. The remaining friction: the
  hcap-positive branch's inner split produces an isFalse branch that
  still carries `h : some (π ++ closureLoans ...) = some π'` (not
  `none = some`), so both branches are closable by the same
  `Option.some_inj` path; and the negation hypotheses' inaccessible
  names do not survive renames across edits. Also the earlier session
  note: `split` on the goal's ite handles BOTH sides in one split.
- The session's meta-finding: the server restarts interrupted this
  proof attempt repeatedly; the parked state above is what the next
  sitting resumes from.

## Landed: the checker's soundness, the robust decomposition (M7's soundness theorem, 2026-12-15)

- **`Borrows_preserves_WFBorrow2`**: every `Borrows` rule is check-only
  (the loan set unchanged) except `allocClosure` (the generalized
  `WFBorrow2_allocClosure`, now for any `κ ≠ .val`).
- **`borrowCheckInstr_bridge`**: an accept verdict is a `Borrows`
  derivation — each instruction's Bool premises bridged by the existing
  soundness lemmas (`noConflictingLoanBool_sound`, the new
  `noLoansBool_sound`).
- **`borrowCheckInstr_sound`** and **`borrowCheckSeq_sound`**: the
  checker's accept verdicts keep `WFBorrow2`, per instruction and over
  whole sequences. **M7's soundness goal is closed.**
- The model gap found and fixed: `Borrows` had no `cast` rule (the
  attenuation is a check-only transfer) — added beside the old ones,
  with the stage-1 preservation's arm.
- The tactic find (the decomposition's payoff): the direct 13-arm ×
  ite-split proof was the fragile path; the bridge avoids the 13-way
  match split entirely with **`change` on the hypothesis** (`change some
  π = some π' at h` / `change (if ... then ... else none) = some π' at
  h`) — `change` reduces the match on a concrete constructor
  definitionally, leaving just the ite for `by_cases`.
- The environment change under which this landed: Lean now runs only on
  hosting01 (the janitor kills lean processes locally). The offload path
  verified: hosting01's elan toolchain builds this repo (5c87523) with
  cached mathlib deps in ~2-3 s incremental; edits are scp'd and built
  detached. No nix is installed there; plain `lake build` with
  `/root/.elan/bin` on PATH works.
- Gates: full Lean build exit 0 on hosting01, 0 sorries, 6/6 store rows,
  50/50 native, 58/58 corpus (local, the existing binary).

## Landed: the general-policy agreement's groundwork (M3 slice 3's first part, 2026-12-15)

- **`MemAgreeFrom n0 P m1 m2`** (Morph/Proofs/Memory/Agree.lean): the
  state-axis agreement for an arbitrary policy, split by the initial
  counter — ids below `n0` agree only where `P` classifies them (the
  attacker-visible blocks; hidden ones may differ), ids at or above it
  agree always (exactly the ids minted during the run: counters start
  at `n0` and never shrink). **No minted-list threading**: the zone is
  a constant parameter of the induction (the agreed design).
- The invariant's components: `n0 ≤ nextBlockId` (the fresh id is always
  in the always-zone), the counters equal, and the zoned lookup
  agreement.
- The authority lemmas: `MemAgreeFrom_allocate` (the fresh heads are
  identical after the counter rewrite; other ids fall through),
  `MemAgreeFrom_free` and `MemAgreeFrom_writeByte` (zone ids: the runs
  hold the same block, so the gate decides identically and the update
  lands identically; out-of-zone ids: `findBlock?_updateBlock_ne`
  leaves every zone lookup untouched), `MemAgreeFrom_readByte` (the
  zone id's read agrees), and `memAgreeFrom_top` (the trivial policy
  recovers slice 2's `MemAgree`).
- **Remaining for the slice's theorem** (the recorded design): the
  environment invariant `CtxLocOK n0 P ctx` (every location bound in
  the context is in-zone) threaded beside `CtxAgreeLow`, and the
  static address discipline (each ref operand is a `refCreate`-chain or
  a pub-classified fvar/bvar) so every evaluated location is in-zone.
  Then the induction mirrors `evalStore_low_agree_full` with the zone
  premises on the ref arms. XL's tail, its own sitting.
- Gates: full Lean build exit 0 on hosting01, 0 sorries.

## Landed: the value zone + the nested-address counterexample (M3 slice 3's design, 2026-12-15)

- **The statement-soundness finding** (verified executably, the pins in
  `Morph/Tests/StoreEvalExec.lean`): the naive general-policy statement
  (`MemAgreeFrom n0 P` alone) is **FALSE**. The program `refLoad (let r
  = refCreate 1 iso int; r)` reads block 0 in both runs (the nested
  refCreate goes through `evalStore`'s catch-all, whose ref arms are the
  D-9 placeholders: location 0 regardless of the policy), so with block
  0 hidden (P false, n0 > 0) the two runs read 7 vs 200. The discipline
  must exclude addresses that reach a ref arm without being minted
  in-run or policy-classified.
- **`ValZone n0 P v`**: a value is zone-clean when any location it
  carries is below `n0` and policy-classified, or at/above `n0`
  (minted). **`CtxLocOK n0 P ctx`**: every free-variable binding is
  zone-clean. The push lemmas (`getFv?_pushBv/_pushBvs`, rfl;
  `CtxLocOK_pushBv/_pushBvs`): the bound-variable stack is irrelevant
  to the free-variable discipline, so the let_/forLoop pushes leave it
  intact.
- **The remaining design, precisely**: the fragment predicate
  `LocPub l e` (every ref arm's operand is a `refCreate`-chain or a
  pub-classified fvar/bvar whose binding is zone-clean) + the
  theorem's IH extended with `ValZone` of the result (so a pushed
  location stays zone-clean); then the induction mirrors
  `evalStore_low_agree_full` with the zone premise supplying each ref
  arm's address agreement. The alternative (threading evalStore's
  let_/if/block/forLoop arms properly, so nested mints are real) is
  the model slice the earlier note records as option (a).
- Gates: `Morph.Proofs.Memory.Agree` + `Morph.Tests.StoreEvalExec`
  green on hosting01, 0 sorries.

## Landed: the general-policy two-axis theorem (M3 slice 3, 2026-12-15)

- **`evalStore_low_agree_general`** (`Morph/Proofs/Memory/AgreeGeneral.lean`,
  green): the two-axis theorem for an arbitrary policy `P` over the
  store fragment of `FirstOrder` with the address discipline
  (`∀ a ∈ refOperands e, LocPub l a`): two runs from contexts agreeing
  on the attacker-visible bindings (with the state context
  location-clean, `CtxLocOK`) and stores agreeing on `MemAgreeFrom n0 P`
  return the same value, leave the stores in the agreement, and any
  address-shaped result is zone-clean (`LocPub l e → ValZone n0 P v1`).
- The machinery: `refOperands` (the address collector, mutual with its
  list/branch helpers), `LocPub` (pub fvar / refCreate / refCast), the
  zone-parameterized `castAt_agree_zone` (the cast reads the block only at
  a zone address), and the catch-all helpers
  (`evalWithFuel_value_agree`, `evalWithFuel_map_mem`).
- **The theorem's soundness was a find, not an assumption**: the naive
  statement (a bare `MemAgreeFrom` premise) is FALSE, proven executably
  by the nested-address pins (a container-hidden refCreate reads
  location 0 through the placeholder path; hidden block 0 diverges 7 vs
  200). The corrected statement's address discipline excludes exactly
  that shape, and the positive pin exhibits the allowed regime (a
  minted-address read agrees across differing hidden blocks).
- Tactic lessons: `obtain ⟨rfl, rfl⟩` on a pair equality from a
  `cases`-bound variable SUBSTITUTES that variable away (reference the
  other component instead, or project with `Prod.mk.injEq`); a
  `cases e` eliminates `e` so later `cases hw : f e` cannot mention it
  (extract helpers taking `e` as a parameter); `change` on the
  hypothesis reduces a constructor match definitionally.
- Gates: full Lean build exit 0 on hosting01 (330 jobs for the tests
  library), 0 sorries.

## Landed: the editor demo (T1 complete, 2026-12-15)

- `docs/lsp-demo.nvim.lua` + the verbatim session in `docs/LSP-DEMO.md`:
  Neovim 0.13's built-in LSP client driving `morph lsp` headless — the
  parse diagnostic through `vim.diagnostic`, the hover and
  go-to-definition through `vim.lsp.buf_request`. T1's row is complete.
- The driver fix the live session exposed: `lspLoop` now flushes stdout
  after every frame (`emit`). An interactive client keeps the pipe open,
  so an unflushed frame would never arrive; the earlier piped tests
  passed only because the process exit flushed.
- The interactive setup snippet (the FileType-morph autocmd) is in the
  demo doc.
- Gates: full morph exe build exit 0 on hosting01, 6/6 store rows,
  50/50 native, 58/58 corpus, 58/58 conformance (36 features) with the
  rebuilt binary.

## Scoped: the nested-ref arms' real cost (2026-12-15)

Re-examined while starting the model completion: adding real
store-threading arms for `let_`/`ifThenElse`/`forLoop`/`block` to
`evalStore` is XL because of `evalStore_frame`'s current shape. It is a
one-shot `cases fuel` + `cases e <;> simp` with **no induction
hypothesis** — every arm today is either a leaf or the catch-all (whose
delegation makes the ref-free case definitional). Real container arms
make the lemma recurse: the `let_` case needs the IH at `a` and at `b`
under the pushed context, `ifThenElse` at the condition and the chosen
branch, `block` over `evalStoreSeq`, and `forLoop` over its iteration
loop whose recursion is non-structural in the expression (only the fuel
induction carries it). So the slice is: (1) the four arms mirroring
`evalHIRStore`'s arm-complete semantics, (2) `evalStore_frame`
restructured as a fuel induction with the container IHs, (3) the Agree
theorems' (slice 2 and general) container cases re-proved against the
real threading instead of the catch-all, (4) `evalStore_heapSafe`'s
container cases (still vacuous under `RefStmts`), and (5) the corpus
rows for the newly-real nested programs. Its own sitting, with the
decision recorded: option (a) is the chosen direction (the placeholder
is a correctness hole, and the fragment exclusion of ordinary
`let r = ...; refLoad r` expressions is worse than the proof cost).

## Scoped: the nested-ref arms, the design completed (2026-12-15)

The full design pass (nothing landed; the step list refined):

- `evalStore`'s `let_` arm mirrors `evalWithFuel`'s exactly with the
  store threaded: `do let (av, m1) ← evalStore fuel m ctx a;
  evalStore fuel m1 (ctx.pushBv av) b`.
- `evalStore_frame` restructures to an induction over the fuel
  generalizing the context, expression, and memory; the `let_` case is
  the only new one (`hasRef` is unconditionally true on the ref
  constructors, so they stay eliminated by the hypothesis), and it uses
  the IH at `a` and at `b` under the pushed context; the arms' Bool
  split is `Bool.or_eq_false_iff`.
- **The final finding: both Agree theorems' inductions are stated at
  FIXED `ctx1 ctx2`** — but the `let_` case must apply the IH to `b`
  under the PUSHED contexts (`ctx1.pushBv av1` / `ctx2.pushBv av2`,
  agreeing by `CtxAgreeLow_pushBv hlow hav`). So the proofs must be
  generalized over the contexts first (`induction fuel generalizing
  ctx1 ctx2`, `hlow` reverted with them), which mechanically touches
  every IH call site in both theorems. That restructure + the arms +
  the frame + the corpus rows is the XL slice; the decision stands
  (option (a)), the design is now complete, and it wants one
  uninterrupted sitting.

## Landed: the nested-ref arms, first slice — `let_` (2026-12-15)

- `evalStore` gained its first real container arm, mirroring
  `evalWithFuel` with the store threaded: `let_ a b` evaluates `a`,
  pushes its value, evaluates `b`. The nested-address pins flipped as
  predicted: `refLoad (let r = refCreate 1; r)` now mints a fresh block
  and reads it (0), never the hidden block 0 (both runs), where the
  placeholder read 7 vs 200.
- `evalStore_frame` restructured as an induction over the fuel
  generalizing ctx/e/m: the `let_` case is the only new one (`hasRef` is
  unconditionally true on the ref constructors), using the IH at `a`
  and at `b` under the pushed context. The IH's argument order follows
  the theorem's binders (`m ctx e`).
- The do-notation find (again): the arm's bind needs
  `simp only [Bind.bind, Option.map_some, Option.bind_some]` — the
  instance projection first, and the map's reduction beside the bind's.
- The Agree theorems needed no case changes (they still compile against
  the new arm and the whole tests library is green at 329 jobs).
- Gates: full Lean build exit 0 on hosting01, 0 sorries, 6/6 store rows,
  50/50 native, 58/58 corpus, 58/58 conformance (36 features) with the
  rebuilt binary; the CLI nested-ref program round-trips (42).
- The remaining arms of the slice: `ifThenElse`, `block`, `forLoop`
  (the last is the only one whose evalStore recursion is
  non-structural in the expression: the fuel induction the frame lemma
  now has is what carries it).

## Landed: the nested-ref arms, second slice — `ifThenElse` (2026-12-15)

- `evalStore`'s `ifThenElse` arm mirrors `evalWithFuel` with the store
  threaded (the condition evaluated, then the chosen branch).
- **The Agree theorems' restructure landed**: both inductions are
  generalized over the contexts (`induction fuel generalizing ctx1
  ctx2`), every IH call carries the context arguments, and each theorem
  gained its explicit `let_` and `ifThenElse` cases (the pushed-context
  IH in the `let_` case: `CtxAgreeLow_pushBv` at the pushed value with
  the goal and the sub-call's hypothesis both rewritten to `av1`; for
  the general theorem `CtxLocOK_pushBv` supplies the state premise
  unchanged).
- The appends' membership discipline: `let_`'s operands are an
  append (no cons) so the haddr proofs use `List.mem_append.mpr`
  (`Or.inl`/`Or.inr` per side); the ref arms keep the cons.
- Gates: full Lean build exit 0 on hosting01 (581 jobs: library +
  tests + the exe), 0 sorries, 6/6 store rows, 50/50 native, 58/58
  corpus, 58/58 conformance (36 features) with the rebuilt binary.
- **Remaining arms** (recorded): `block` needs the seq frame and the
  frame lemma mutually (each uses the other: the seq frame's element
  step is the frame at the same fuel, the frame's block case is the seq
  frame) — a mutual-theorem restructure; `forLoop` needs the loop
  invariant over the iteration recursion (the fuel induction carries
  it, the iteration counter is the wrinkle). Both are their own slice.

## Scoped: the `block` arm's refined findings (2026-12-15)

The attempt reverted (the tree stays green with `let_`/`ifThenElse`).
What the pass established, for the next sitting:

- `evalStore`/`evalStoreSeq` are **mutual**, so their equations are
  non-definitional (well-founded recursion): `rfl` cannot reduce them,
  `simp only [evalStoreSeq]` cannot discharge the conditional premises
  (`x = [] → False`), and only a full `simp` rewrites them (which then
  over-normalizes the shape the IH rewrite needs).
- The clean path is the **conjunction trick**: one theorem
  `evalStore_frame_and_seq fuel` = (the frame over e) ∧ (the seq frame
  over es), proved by fuel induction where the IH carries BOTH at the
  predecessor: the frame's `block` case uses the IH's seq component
  (at the same fuel), the seq's cons case uses the IH's frame component
  (at the element). No mutual theorems (Lean's mutual blocks do not let
  proofs use each other).
- The seq statement's useful form generalizes the continuation:
  `evalStoreSeq fuel m ctx es >>= (fun p => k p.1 >>= fun r => some (r,
  p.2)) = ((es.mapM (evalWithFuel fuel ctx)) >>= k).map (fun r => (r,
  m))` — instantiated at `k` = last-or-unit for the block's value shape.
- `forLoop` remains the last arm (the loop invariant over the iteration
  recursion).

## Scoped: the `block` arm's second attempt, parked with two findings (2026-12-16)

The conjunction-trick attempt (v2, with the probe-proven equation
`have`s) reached two contradictory errors in the same ifThenElse case:
**402:12 "No goals to be solved"** (the `| _ => rfl` after the bool
branches) and **407:8 "`simp` made no progress"** (the same line after
a different edit) — the case's goal structure changes shape between
edits, so the two errors are two different failure modes of the same
unfinished branch, not two independent problems. Both attempts parked;
the tree stays green with `let_`/`ifThenElse`.

The two findings for the next attempt:
1. **The inner fallbacks are load-bearing**: removing `| _ => rfl`
   after the bool branches triggers "Alternative `int` has not been
   provided" — the `cases v`/`cases cv` splits genuinely need their
   catch-alls (the non-bool values close by `rfl`, the non-lit
   constructors too), so the fallbacks stay; the "No goals" at the
   fallback must mean an earlier tactic over-closed that branch — the
   prime suspect is `rw [ihE m ctx c hhc]` firing before the
   `cases hx` (try reordering: cases first, rw inside the some-branch).
2. **The frame's catch-all cannot be `rfl`**: the ref constructors
   reach it (`rfl` fails on `refCreate`/`refLoad` — their evalStore
   arms are non-definitional) — so the catch-all keeps the explicit
   `simp [hasRef, ...] at h ⊢` (which closes them by the
   contradiction, since `hasRef` is true there).

The conjunction's nil/cons seq cases and the let_/block arms were
never the blockers; the ifThenElse case's structure is. XL continues.

## Scoped: the `block` arm's third pass — the helper-lemma design (2026-12-16)

The conjunction-trick attempt v5 (with the fuel alignment fixed — the
statement's frame at `fuel + 1` is correct, and the succ-case's goals
are at `fuel + 2` with the arms' sub-evals at `fuel + 1`, matching the
IH) reached the same wall from a new angle: the ite-arms' RHS needs
`evalWithFuel (fuel + 2) (.let_ a b)` unfolded to expose the
`evalWithFuel (fuel + 1) ctx a` subterm that `hx` substitutes — but
`simp only [Morph.Executable.evalWithFuel]` unfolds the BODY's clean
`evalWithFuel (fuel + 1) (ctx.pushBv v1) b` too, which `ihE`'s RHS needs
intact. The over-unfold/under-unfold tension is structural.

**The next attempt's design** (recorded): prove each arm's desugar as a
standalone `have` FIRST, by `rfl` where definitional or by the equation
lemmas, e.g.
`have hlet : evalStore (fuel + 2) m ctx (.let_ a b) = evalStore (fuel + 1) m ctx a >>= fun p => evalStore (fuel + 2) p.2 (ctx.pushBv p.1) b := rfl`
and the same for `evalWithFuel`'s arms — then the case's goal is stated
in the clean-application form from the start, the IH rewrites fire on
clean applications, and no unfold is needed inside the branch. The
`show`-statements then reference the `have`s' shapes. This isolates the
desugar per arm and sidesteps the simp-unfold recursion entirely.
XL, its own uninterrupted sitting (with the frame-at-`fuel + 1`
statement confirmed correct — the fuel alignment is NOT the blocker).

## Scoped: the `block` arm, the fifth attempt's finding — the fuel architecture (2026-12-16)

The fifth pass (with the show-based reduction and the correct statement)
reached the fuel-accounting wall, now understood precisely:

- `evalStore (n+2) m ctx (.block es)` evaluates its elements via
  `evalStoreSeq (n+1)` — whose cons-arm evaluates each element at `n`.
- `evalWithFuel (n+2) ctx (.block es)` evaluates them via `evalWithFuel
  (n+1) ctx` — one level HIGHER.
- So the seq-frame's element-agreement is `evalStore n ↔ evalWithFuel
  n` — the frame at `n` — while the conjunction's IH at that point is
  the frame at `n+1`. The mismatch is one level, and it moves with
  every restatement (the frame at `fuel+1` shifts it to `n+1` vs the
  mapM at `n`; the frame at `fuel` shifts it to `n-1` vs `n`).

**The clean resolution**: the seq-frame's statement must quantify the
pure side's fuel independently — `evalStoreSeq (n+1) m ctx es >>= k =
(es.mapM (evalWithFuel n ctx) >>= k).map (·,m)` with the element step
using the frame at `n` — and the conjunction's IH must carry the frame
at BOTH `n` and `n+1` (two components, or the frame statement
generalized over the fuel with a monotonicity lemma
`evalWithFuel n = evalWithFuel (n+1)` for ref-free expressions whose
evaluation consumes at most n — itself provable but nontrivial). This
is the XL slice's real core; the `let_`/`ifThenElse` arms avoided it
only because their sub-evals stay at the same fuel as the IH.

The tree stays green with `let_`/`ifThenElse`; the pins, the frame, and
every landed theorem are unaffected. The `block`/`forLoop` arms are
parked at this precise state for a dedicated sitting.

## Scoped: the `block` arm, the monotonicity design (2026-12-16, the sixth pass)

The monotonicity path's design, now concrete:

- **The monotonicity lemma**: `evalWithFuel_mono`: `∀ fuel ctx e,
  hasRef e = false → evalWithFuel fuel ctx e = evalWithFuel (fuel + 1)
  ctx e`. Provable by fuel induction generalizing the context: the
  container arms (let_, ifThenElse, block, forLoop, match_) push the
  SAME fuel to their sub-evals, so each case is the IH at the
  sub-expression; the leaves and the ref arms (excluded by the
  hypothesis) are rfl. The lemma's placement: Morph/StoreEval.lean,
  after `hasRef`.
- **The seq-frame's statement** (the mapM's fuel chosen): 
  `evalStoreSeq fuel m ctx es >>= k = (es.mapM
  (evalWithFuel fuel ctx) >>= k).map (·, m)` — the mapM at the SAME
  fuel as the seq. The cons-case: the element `evalStore (fuel - 1)`
  (the cons-arm drops one fuel) vs the mapM's element `evalWithFuel
  fuel` — bridged by the monotonicity's instance at `fuel - 1`
  (`evalWithFuel (fuel - 1) = evalWithFuel fuel` — the Nat-shape needs
  care: state the seq with the fuel+1 shape instead:
  `evalStoreSeq (fuel + 1) m ctx es >>= k = (es.mapM
  (evalWithFuel fuel ctx) >>= k).map (·, m)` — the element
  `evalStore fuel` bridged to `evalWithFuel fuel` directly by the IH's
  frame at `fuel`).
- **The conjunction's shape** (the two components, at the fuel+1
  shape): the frame `evalStore (fuel + 1) ↔ evalWithFuel (fuel + 1)`
  and the seq above. The succ case: the frame's let_/ifThenElse
  sub-evals at `fuel + 1` (the IH's frame at `fuel + 1` ✓); the frame's
  block case: the seq at `fuel + 1` (the IH's seq ✓) with the mapM at
  `fuel` (the RHS's mapM: `evalWithFuel fuel` — the block's elements at
  one lower than the block's own fuel ✓); the seq's cons: the element
  `evalStore fuel` (the IH's frame at `fuel` ✓) and the mapM's element
  `evalWithFuel fuel` ✓ — all consistent.
- The wrinkle: the frame's own block case at `fuel + 1` consumes the
  seq component at `fuel + 1` whose mapM is at `fuel` — while the
  block's pure side (`evalWithFuel (fuel + 1)` on the block) evaluates
  the elements at `fuel` — MATCHING ✓. The remaining check: the seq's
  nil/cons cases' k-shapes and the `forLoop` invariant.
- The tree stays green with `let_`/`ifThenElse`; the pins, the frame,
  and every landed theorem are unaffected. XL, one dedicated sitting.

## Scoped: the monotonicity path is DEAD (the block arm's seventh pass, 2026-12-16)

The recorded monotonicity path is **invalid**, verified executably:
`evalWithFuel 1 ctx (.let_ 5 5) = none` but `evalWithFuel 2 ctx (.let_
5 5) = some (.lit 5)` — more fuel genuinely changes a container's
result (the container arms' sub-evals drop one fuel, so fuel-gating is
real). The seq-frame's element-bridge via the monotonicity is dead.

**What remains for the `block` arm**, given no fuel-monotonicity:
- The seq-frame's element-agreement must be at the element's own fuel
  (`evalStore (n-1) ↔ evalWithFuel (n-1)` — the frame at `n-1`), while
  the block's pure side evaluates the elements at `n`
  (`evalWithFuel n ctx` inside the block-arm at `n+1`). The one-level
  mismatch is structural: the checker's `evalStoreSeq` and the pure
  `mapM` run at different fuel-depths by construction.
- The candidate architectures: (i) the two-frame conjunction (the
  frame at `n` + the seq-frame at `n` whose element step uses the frame
  at `n-1` — the IH's own ih, inaccessible directly) — needs the
  double-induction or the well-founded reorder; (ii) restate the frame
  with the fuel-quantified premise `∀ n' ≥ n, ...` — blocked: the
  element's fuel is BELOW the seq's, the wrong direction; (iii) prove
  the frame only for the fuel where the expression evaluates (a
  success-indexed statement) — a restructure of the theorem's shape.
- The honest assessment: the `block`/`forLoop` arms are the project's
  hardest open proof, six attempts deep with each attempt producing
  durable findings. The tree stays green with `let_`/`ifThenElse`;
  every landed theorem is unaffected. The arms want a dedicated
  research sitting, not a slice.

## Scoped: the `block` arm, the seventh pass — the v7 findings (2026-12-16)

The unfold-first attempt (v7) with the correct fuel-aligned statement
(the frame at `fuel + 1`, the seq at `fuel + 1` with the mapM at
`fuel`) reached four issue classes:

1. **The IH's signature has no fuel argument** — the conjunction's
   components are stated with the outer theorem's `fuel + 1` fixed, so
   the succ-case's IH is `ihE : ∀ m ctx e, hasRef e = false →
   evalStore (fuel + 1) m ctx e = ...` — the calls are `ihE m ctx a
   hha`, no fuel argument. The v7's calls carried a spurious fuel arg.
2. **`obtain ⟨hha, hhb⟩ := h` consumes `h`** — the subsequent `unfold
   ... at h` fails. The unfold must target `⊢` only (the hypotheses'
   hasRef shape is already in the simp-only form).
3. **The frame's shape change cascades**: stating the frame at
   `fuel + 1` (instead of `fuel`) breaks every downstream consumer
   (`evalStore_low_agree_full`'s and AgreeGeneral's catch-alls call
   `evalStore_frame` with the old fuel shape). The shape change needs
   the consumers updated in the same slice — more surface than one
   sitting.
4. **The zero case's containers**: `evalStore 1 (.let_ a b) =
   evalStore 0 ... = none` and `evalWithFuel 1 (.let_ a b) =
   evalWithFuel 0 ... = none` — both none, but the simp needs the
   evalWithFuel 0 = none fact explicit (the 0-arm's equation lemma).

The accumulated tactical state for the dedicated sitting: the
statement is correct (the frame at `fuel + 1`, the seq at `fuel + 1`
with the mapM at `fuel`); the arm-by-arm structure is
unfold-at-⊢-only, the clean applications from the unfold, the IH calls
without a fuel arg, the ite/none branches via the evalWithFuel-unfold +
hx substitution, and the downstream consumers updated. XL, one
uninterrupted sitting with the 581-job build as the final gate.

## Scoped: the `block` arm — the mutual-theorem architecture (2026-12-17)

The eighth pass's design finding: the correct architecture is the
**mutual-theorem block** — `evalStore_frame_mut` and
`evalStoreSeq_frame_mut` in one `mutual` block, each proof using the
other at the SAME fuel (the frame's block case: the seq-frame's instance
with k := last-or-unit; the seq's cons case: the frame's instance for
the element). The fuel mismatch that killed the conjunction attempts
disappears: the seq's cons-element is `evalStore fuel` and the frame's
instance is at `fuel` — the same level, by the mutual structure.

The one remaining obstacle: **termination** — the mutual recursion does
not decrease structurally (the block case calls the seq at the same
fuel over smaller sub-expressions; the seq's cons calls the frame at
the same fuel over a smaller expression), so the block needs an
explicit `termination_by` with a lexicographic measure (the fuel, then
the expression's size). Lean 4's mutual blocks support `termination_by`
across the block.

The session's meta-lesson: this arm is the project's hardest proof —
eight passes, each with durable findings; the tenth sitting should
start here, with the mutual-block skeleton and `termination_by (fuel,
exprSize)` as the first move.

## Also open

- The `lowerCallStmts_total` nop-case dependent-elimination forensics
  (the `cases fuel` / `some henv = hlam.1 lastVal` equation puzzle):
  STALE — the full suite (including `lowerCallStmts_total` with the
  read-arm) builds green since 031a344; revisit only if it resurfaces.

## Landed-in-flight: the `block` arm, the ninth pass — the realignment (2026-12-19)

**The discovery that dissolved the wall**: the fuel cascade lived in
`evalStoreSeq`'s definition (each successive element one level down) while
the docstring promised "each element gets the full fuel" — and the pure
`.block` maps its elements at one level under the block's own fuel. With
the block arm **inlined in `evalStore`** (head evaluated+discarded, tail
recursed at `fuel + 1` over the smaller `.block es'`), both sides are
element-aligned at the same fuel and the whole fuel-induction apparatus
becomes unnecessary.

**The landed shape** (Morph/StoreEval.lean):
1. `evalStore` gains the real block arm (`[]` → unit, `[e]` → the
   element, ≥2 → head discarded + tail at `fuel + 1`), making the def
   well-founded (`termination_by (fuel, sizeOf e)`; the tail call keeps
   fuel and shrinks the expression — the fuel-only structural recursion
   is gone).
2. `evalStore_frame` is re-proven by **size induction** with the fuel
   quantified inside (`evalStore_frame_size`), same public signature —
   every downstream consumer (ActorStore, the pins) keeps its scope.
3. The WF conversion's cost, all paid: `refCast_spec`'s coercion became
   `simp only [evalStore] at heval`; `NeverRefuses.evalStore`'s `rfl`s
   became `by simp [evalStore]`; the five executable pins became
   `native_decide` (the `Morph/Tests` style; two of them need `simp`
   since `Expr` lacks `DecidableEq`). No other module needed changes:
   the codebase's evalStore consumers are all simp-based, and
   `native_decide` is immune to definitional-unfolding changes.
4. **New technical facts** (they cost real debugging): the generated
   `SizeOf` instance is `Expr._sizeOf_inst` delegating to
   `Expr._sizeOf_1` (an `Expr.rec`), and `sizeOf (Expr.block es) =
   1 + sizeOf es` is NOT `rfl` for symbolic `es` — it closes by `simp`
   (the auto-generated constructor-size lemmas are in the default simp
   set). Concrete-fuel `rfl` on the WF def reduces fine (the acc chain
   computes); symbolic `fuel + 1` needs the equations via simp.
   A `#check` of a WF equation lemma mid-module hung elaboration
   (>10 min, no heartbeat fire) — do not probe WF equation lemmas with
   `#check` inside the module under elaboration.
5. `evalStore_low_agree_full` is restructured to the size form
   (`evalStore_low_agree_size`, fuel quantified inside — the block
   tail's agreement at `fuel + 1` needs it; the v7 finding's cure),
   with the block case proved directly (nil / singleton / ≥2 — the
   head's agreement yields the store agreement, the tail's the values),
   and the original signature kept as a corollary. The ten IH-callsites
   gained the `l … fuel … size` arguments via per-constructor
   `sizeOf … = 1 + …` equations (simp-closed; omega needs no positivity
   facts — every term is a natural).

**In flight at this writing**: StoreEval green (the olean build
detached); Agree's size restructure written and awaiting its build;
`forLoop` stays parked at the catch-all (its loop correspondence is the
remaining Group-D slice, unchanged in scope). The corpus gates
(58/58, 6/6 store) and the full Lean suite are the landing gate.

### The ninth pass, addendum: the hang, localized (2026-12-19, later)

The full-frame build **hangs** (elaboration, no heartbeat fire, >10 min
silent) — and the sorry-bomb bisection pinned it: with `let_`/
`ifThenElse` truncated to `sorry`, the module elaborates fast (EXIT=0);
with them intact, it hangs. **The hang is in those two cases'
`simp only [evalStore, Morph.Executable.evalWithFuel]` unfolds against
the WF-compiled `evalStore`'s `@[defeq]` equations.** The cross-build
pattern confirms it: every completing build had the frame abort at an
early error (the `rfl`-failing sizeOf equations, the unknown-`es'`
haves) before those simp calls ran; iteration-3 was simply the first
run in which the frame's tactic block executed to completion. Test A's
"clean pass" was a grep artifact — lean-direct prints errors as
`FILE:LINE: error:`, and the piped `timeout` exit code was swallowed.

The defs themselves (the WF `evalStore` with the inlined block arm +
`evalStoreSeq`) compile fast and clean — proven by the
definitions-only build (EXIT=0). The architecture stands; the blocker
is tactical.

**Resume recipe** (the next sitting, in order):
1. Re-apply the two definition edits and the frame edit to
   `Morph/StoreEval.lean` (the edit scripts are in the session log; the
   frame's canonical text = the size form with the hEqB/hszT/hhrest
   haves, the have-form rewrites, and the bare-`simp` getLast step).
2. In the `let_`/`ifThenElse` cases, replace
   `simp only [evalStore, Morph.Executable.evalWithFuel]` with
   targeted rewrites (`rw [evalStore.eq_def]` then iota, or the
   specific leaf equations via `show`-normalized succ-form goals) —
   the goal is to keep the `@[defeq]` equations out of simp's
   rewrite set on symbolic-fuel terms while still unfolding the
   scrutinee's own constructor case.
3. Re-land the pins: three stay `native_decide`; the two
   `Expr`/`MemByte`-typed ones need `by simp [evalStore] <;> rfl`
   tested **in isolation** (the memory-op variants hang — do not add
   `Morph.Memory.*` to the simp set).
4. Re-apply the Agree size restructure (written and scp'd once
   already; the text is in the session log) once StoreEval is green.
5. Full Lean suite + 58/58 corpus + 6/6 store rows, then commit.


## Proof conventions: the WF section (from the ninth pass, 2026-12-19)

Well-founded (`termination_by`) definitions change what the tactic
layer can assume. The rules, each earned in the ninth pass:

1. **Never `simp [recursiveDef]` on terms with symbolic recursive
   arguments.** The WF def's `@[defeq]` equations enter simp's rewrite
   set; on symbolic fuel the unfolds stall mid-cascade and the
   elaboration hangs without firing heartbeats. Use
   `rw [def.eq_def]` + iota, or the specific leaf equation, instead.
2. **SizeOf equations close by `simp`, never `rfl`.** The generated
   instance is an `Expr.rec`-shaped function (`T._sizeOf_inst` →
   `T._sizeOf_1`); `sizeOf (C x …) = 1 + …` is not `rfl` for symbolic
   arguments but closes by simp (the constructor-size lemmas are in the
   default set). omega then needs no positivity facts — every term is a
   natural.
3. **Concrete-fuel `rfl` on a WF def reduces fine** (the acc chain
   computes); symbolic `fuel + 1` needs the equations via the
   `show`-to-`Nat.succ` normalization when simp's key misses.
4. **Never `#check`/`#print` a WF equation lemma inside the module
   under elaboration** — it hung elaboration >10 min with no heartbeat
   fire.
5. **`native_decide` is immune to definitional-unfolding changes** —
   the executable-behavior pins survive WF conversions untouched; prefer
   it (the `Morph/Tests` style) over `rfl` for behavior pins.
   `by simp [evalStore] <;> rfl` is the fallback for pins whose types
   lack `DecidableEq` — and never add `Morph.Memory.*` defs to that
   simp set (hangs).

### The tenth pass, addendum: the hang is dead (2026-12-19, closing)

**The fix found**: the recipe's step 2 has its concrete shape — **the
split simp**. `simp only [evalStore, Morph.Executable.evalWithFuel]`
(joint) hangs; `simp only [evalStore]` followed by
`simp only [Morph.Executable.evalWithFuel]` (separate) elaborates fast.
The WF-def's `@[defeq]` equations and the structural def's equations
must never share one simp-only call on symbolic-fuel terms. The WF
conventions' rule 1 is amended accordingly: the two equation sets are
split, not merely avoided.

**What compiles now** (branch `wip-block-arm`, the exact in-flight
state): the WF `evalStore` with the inlined block arm, the full
size-form frame with the block case's nil/singleton/≥2 structure, the
NeverRefuses proofs via `rw [evalStore.eq_def (fuel + 1) m ctx e]`
(the rewrite alone closes — its built-in rfl reduces the one-level
match), the refCast_spec simp-unfold, and all five pins in their
final forms (three `native_decide`, two `by simp [evalStore] <;> rfl`).
Elaboration: no hang, four residue goals — all in the ≥2-tail's
mapM/lastOrUnit identification.

**The residues** (the next sitting's only proof work; the shapes are in
hosting01's `/tmp/t16.log`): the none-hm case needs the mapM_cons →
hx-none chain closed; the nil-vs case's contradiction; the cons case's
lastOrUnit identification (`(w :: vs0).getLast?.getD` vs the bind-chain
form). The working tactic pattern: unfold `evalWithFuel` first, then
`cases hm : (e'' :: es'').mapM …` on the raw shape, then `hm` as a simp
rule (its substitution reaches the occurrences `mapM_cons` creates
afterwards) plus `hx` for the element terms the cons-unfold
re-creates. Two to four tactic iterations by the prior convergence
rate.

**Then**: the suite + 58/58 corpus + 6/6 store rows, the Agree size
re-land (written once already), the D-5 conditional resolves itself
(the freeze list carries it), and the packet's §4 amend. The branch
`wip-block-arm` holds the exact state; main stays green at `95f6cac`.

### The endgame, iteration 1 (2026-12-19, latest)

The tenth pass's endgame opened on branch `wip-block-arm`. Progress:
the hne lemma restored (deleting it had broken the nil-vs case's
vacuous closure — the `unit = v`-shaped residue was the missing
contradiction), the cons case's simp needs `hx` (the mapM_cons unfold
re-creates the element term after the cases-hx substitution), and the
none-hx case's eq_def route fires: `rw [evalWithFuel.eq_def …]`
rewrites the goal's RHS to the match-term with the hx-none substituted.
Two residues remain, both the same mechanism: the `mapM_cons` rewrite
fails inside the *unreduced* match-term (the iota must be forced before
it — try `simp only` with the hx/eq rules first, which reduces matchers,
then the mapM step), and the cons case's hx rule doesn't reach the
regenerated element. The residuals are in hosting01's `/tmp/e1.log`.
One to two tactic iterations remain by the convergence rate.

### The endgame, iteration 2: StoreEval GREEN (2026-12-19, latest)

**StoreEval compiles green with the block arm landed**: two consecutive
clean elaborations (exit 0, 0 errors, 0 sorry) of the WF `evalStore`
with the inlined block arm, the full size-form frame (the block case's
nil/singleton/≥2 structure complete), the NeverRefuses eq_def proofs,
refCast_spec, and all five pins. The endgame-iteration-1's two residues
were **elaboration flakes** — the identical file compiled clean on the
immediately following runs; the errors were not reproducible. (Lesson:
a lean-direct failure with tactic-level errors on a just-edited file
deserves one rerun before a diagnosis cycle.)

**Remaining to land the block arm** (the next sitting, mechanical):
1. `lake build Morph` — the full suite green (the WF conversion's
   downstream: Agree, Safety, ActorStore, Driver, StoreLower, Tests).
2. The 58/58 conformance + 6/6 store rows + the 50/50 native gates.
3. The Agree size re-land (the written restructure) **only if** the
   suite shows the old fuel-induction Agree failing against the new
   evalStore — with StoreEval's structural version on main the suite
   is green as-is, so the re-land rides WITH the block arm's merge.
4. The merge to main → the D-5 conditional fires (the freeze list
   carries it) → the packet's §4 amend (one line).

Branch `wip-block-arm` holds the exact state; main stays green.

### The endgame, iteration 3: the Agree re-land in flight (2026-12-19, latest)

The size-restructure replayed onto the branch (the header swap, the
per-case sizeOf haves, the ten IH-callsite transforms, the block case,
the delegate). Nine errors, two classes: a stacked-docstring parse
break at the header swap (the new docstring landed after the old
theorem's docstring — remove the older one), and unknown identifiers at
the five hEq insertion points (inspect the binder scope at the
cases-hfo arms). The shapes are in hosting01's `/tmp/a1.log`. StoreEval
is green on this branch (two consecutive clean runs); the Agree
re-land is the only thing between the branch and the suite gates.
### The endgame, iteration 4: the Agree hang (2026-12-20, latest)

Both syntactic fixes applied and committed (the stacked docstring
removed; the five hEq identifiers qualified to `Syntax.Expr.*`). The
Agree elaboration now **hangs** (exit 124, silent, no heartbeat fire) —
the `simp only [evalStore] at h1 h2` calls against the WF equations
hang in this module even though the same pattern compiled in
StoreEval's frame. The difference to hunt: StoreEval's calls ran on
goals whose fuel was cased to `fuel'.succ` constructor shape; the
Agree's run after `rcases fuel` where the hypotheses carry `fuel + 1`
in HAdd shape — the dtree-key direction may be inverted here.

**The bisect plan** (the next sitting, sorry-bomb pattern):
1. Bomb the block case's three sub-branches one at a time (nil /
   singleton / ≥2) — localize which branch's tactics hang.
2. Within the hanging branch, replace `simp only [evalStore] at h1 h2`
   with `rw [evalStore.eq_def (fuel + 1) m ctx e] at h1 h2` + iota —
   the NeverRefuses idiom, which is proven fast.
3. The hEq haves' `by simp` are proven fast (the probes) — not
   suspects.

Branch `wip-block-arm` holds the exact state; main stays green at the
ledger's iteration-3 note.

### The endgame, iteration 5 (2026-12-20, latest)

**The root cause, corrected**: the "elaboration flakes" were the
environment-dependent equation ambiguity of the WF `evalStore`'s
`@[defeq]` equation set (the catch-all's pattern overlaps the block
arm's; which one simp picks varies with the olean state). The fix is
named helper lemmas (`evalStore_block_nil/singleton/cons`, proved via
`rw [evalStore.eq_def …]` so the kernel's reduction decides the arm),
in succ-form so `rw` matches syntactically.

**State on `wip-block-arm` (`923bac0`)**: the frame's ≥2 branch is
through the helper rewrite and the ih at `fuel'.succ`; **two goals
remain, both the last-element identification** (the RHS's bind-form
tail vs `lastOrUnit`). The recorded fix: fold the bind back with
`← List.mapM_cons`, then the lemma
`o ≠ some [] → (match Option.map (v :: ·) o with | vs' => vs'.getLast!) =
Option.map lastOrUnit o` (proved by cases on o/xs; the nonempty case
needs `getLast!_cons_cons`-style simp lemmas from the default set).
After that: the Agree re-land with the same helpers, the suite, the
gates, the merge.
