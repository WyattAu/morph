# The untimed workshop: every piece of work that can start today

> The companion of `docs/ROADMAP-5Y.md`. The roadmap is ordered by time; this
> file is ordered by *blocking*. **Untimed** means: no dated decision, no
> external sign-off, no waiting on a future compiler or maintainer - an item
> here starts from `main` today, with the gates that already exist.
>
> Written 2026-12-10 at `0df6ae6`. The inventory is meant to be exhaustive
> over the current tree; a new item is added when it is discovered, never
> silently dropped. Inventory current as of 2026-12-14 at `f776322`: a ✅
> ID marks the item landed — `docs/BUILD-FIRST-LEDGER.md` carries the
> entry (the slices, the evidence, the gates). Unmarked rows are open.

---

## 0. What is not in here (the time-gated list)

- The **1.0 sign-off** (the maintainer) and the release dates.
- The **certification** and the **pilots** (external bodies, real users).
- Anything whose exit criterion is a **date** rather than an artifact.

Dependencies between work items are NOT time gates: `C1` (the reference
lowering) is untimed work, and `M6` (the typed store model) depends on it -
that is a sequence, not a wait.

## 1. The operating model

A **lane** is a workstream that owns a set of files. Lanes run in parallel,
one worktree each; two lanes never write the same file (the lane matrix,
§4). Every item carries a size, its lane, its dependencies, and its
definition of done (§3).

- **Sizing**: S = one sitting; M = one to three days; L = a week;
  XL = a sprint or more.
- **Definition of done** (every item): the artifact exists; the relevant
  gates pass (the full suite for a model change, `native`/`corpus` for a
  compiler change, the workspace tests for a runtime change); the ledger
  entry is written; the commit is pushed.
- **The merge queue**: one lane at a time merges into `main`; every merge
  runs the full gates; a red gate ejects the lane back to its worktree.
- **The ledger**: `docs/BUILD-FIRST-LEDGER.md` is the workshop's log. Each
  merged item is one entry (slice, evidence, lesson).
- **Telemetry**: items merged per week, gate pass rate, open `sorry` debt
  (must stay 0), and the count of items blocked on a dependency (the
  workshop's health signal).

## 2. The inventory

### 2.1 The proof and model surface (M)

| ID | Item | Size | Depends on | Done means |
|---|---|---|---|---|
| ✅ M1 | The store-threaded `DeadlockWitness` (the D4 design: the store's refusal reasons are more than the actor's) | L | - | the witness type + the stuck bridge on `stepActorStore` |
| ✅ M2 | `stepActorStore` progress: the fragment whose store evaluation cannot refuse, and `actors_progress` on it | XL | ✅ M1 | the theorem |
| ◐ M3 | The OCap noninterference's value-taint axis — slices 1-2 landed (the store agreement's groundwork + `evalStore_two_axis` over the ref-free fragment, then `evalStore_low_agree_full` over the store fragment with the full-agreement base, 2026-12-14); the general-policy version (the attacker-visible blocks only, the minted-id tracking) is slice 3, recorded in the ledger |
| ✅ M4 | The `AccessGraph` instantiation over the store (ADR-041 step 2: nodes = blocks + root, `Allowed` = the rights predicate) | L | - | the instantiation + the spec lemmas transferred |
| ✅ M5 | The store canonical form: `IdsBelow` + `IdsFresh` imply the exact id set; `NoDup` of the block ids; the update's id-map invariance | M | - | the theorems |
| ✅ M6 | The typed store model: the value encoding per `Typ`, the roundtrip, sizes and alignments | XL | ✅ C1 | the encoding + the roundtrip theorem |
| ✅ M7 | The borrow checker: the executable transfer + its soundness (`WFBorrow2` preserved per instruction and per sequence, 2026-12-15: the bridge to `Borrows` + the judgment-level invariant + the generalized loan-growing lemma) | XL | - | the checker + the soundness theorem |
| ✅ M8 | The `Specs/MemoryModel` projection: all 34 theorems classified (28 bridged, 6 superseded with counterparts named) in the module header (ADR-037) | M | - | the classification table + the bridged list |
| ✅ M9 | The `HeapView` bridge: the remaining view lemmas over the store authority | M | - | the lemmas |
| ✅ M10 | Store determinism and congruence: equal stores evaluate equally; the agreement lemmas the bisimulations reuse | S | - | the lemmas |
| ✅ M11 | The send-form store dispatch's invariant (the operand fragment's store facts) | M | - | the invariant |
| ✅ M12 | The multi-step store invariant: a `List` of steps keeps `HeapSafe` + rights monotone | S | - | the iteration theorem |
| ✅ M13 | The store-free differential: for every expression with `hasRef = false`, `evalStore` = `evalWithFuel` (the frame lemma exercised as a test corpus) | S | - | the pins |
| ✅ M14 | The `RefStmtsStrict` minting bound applied to the NI's premises (the go-live property documented) | S | - | the note |

### 2.2 The compiler surface (C)

| ID | Item | Size | Depends on | Done means |
|---|---|---|---|---|
| ✅ C1 | **The reference lowering**: the runtime reference representation and the Cranelift arms for `refCreate/refLoad/refStore/refFree/refCast` | XL | - | the store programs agree natively |
| ✅ C2 | The typed ABI lowering (sizes from `Typ`, alignment, the value encoding) | XL | C1, M6 | the typed programs agree |
| ✅ C3 | The parser: the paren-comma multi-actual call form | S | - | the case in the corpus |
| ✅ C4 | Unary minus | S | - | the case in the corpus |
| ✅ C5 | `match` at statement level | L | - | the case in the corpus |
| ✅ C6 | Closures in argument position | L | - | the case |
| ✅ C7 | Nested calls in argument position | M | - | the case |
| ✅ C8 | The stdlib builtins: `len`, slices, string search, conversions | L | - | each with its runtime symbol and its corpus case |
| ✅ C9 | The diagnostics: spans and messages for the common errors | M | - | the error corpus |
| ✅ C10 | The differential corpus generator and the per-feature cases | M | - | every feature has a case |
| ✅ C11 | The conformance suite v1 (the corpus as a public artifact) | M | ✅ C10 | the suite |
| ✅ C12 | The incremental compilation cache | L | - | the warm/cold build times |
| ✅ C13 | Float and pointer source syntax | L | - | the cases |

### 2.3 The runtime surface (R)

| ID | Item | Size | Depends on | Done means |
|---|---|---|---|---|
| ✅ R1 | The store representation in Rust (blocks with rights) | L | - | the type + the tests |
| ✅ R2 | The actor step over the store | L | R1, C1 | the integration test |
| ✅ R3 | The scheduler fairness tests and the stress harness | M | - | the harness |
| ✅ R4 | The MPSC and deque property tests | M | - | the tests |
| ✅ R5 | The FFI boundary: `marshal`/`unmarshal` completed and matched by the model | M | - | the tests |
| ✅ R6 | The benchmark suite (the compiler, the runtime, the proofs' build) | M | - | the report |

### 2.4 The tooling surface (T)

| ID | Item | Size | Depends on | Done means |
|---|---|---|---|---|
| ◐ T1 | The LSP MVP — diagnostics + hover + go-to-definition landed (`morph lsp`, 2026-12-15: the parse diagnostics from structured positions, the let-bound hover, the token-scan go-to-definition; the demo in `docs/LSP-DEMO.md`); the editor demo remains (type-carrying hover needs the checker's spans first) |
| ✅ T2 | The formatter | L | - | the stable output |
| ✅ T3 | The debugger (DAP or the minimal trace) — the REPL/minimal-trace core (2026-12-10) + the worked demo (`docs/DEBUGGER-DEMO.md`, 2026-12-14); DAP/step-through remains future work | XL | - | the demo |
| ✅ T4 | The profiler | L | - | the report |
| ✅ T5 | The docs site (the API and the language guide) | M | - | the site builds |
| ✅ T6 | The benchmark dashboard | S | ✅ R6 | the page |

### 2.5 The workshop surface (X)

| ID | Item | Size | Done means |
|---|---|---|---|
| X1 | The lane matrix and the file-ownership map (this document, kept current) | S | the matrix in §4 |
| X2 | The work-item ledger schema (id, lane, size, deps, done) | S | the template |
| X3 | The gate matrix per lane (which gates a lane runs before merging) | S | the matrix |
| X4 | The merge queue and the conflict protocol | S | the protocol |
| X5 | The subagent dispatch protocol (context, return contract) | S | the protocol |
| X6 | The telemetry dashboard (items/week, gate pass rate, blocked count) | S | the page |
| X7 | The handoff protocol (the plan ledger, the resume block) | S | the template |

## 3. The dependency graph

```
C1 ──> C2 ──> M6
M6 ──> (the typed OCap NI restatement)
M1 ──> M2
M4, M5, M7, M8, M9, M10, M11, M12, M13, M14 ──> independent
C3, C4, C5, C6, C7, C8, C9, C10, C12, C13 ──> independent (C10 feeds C11)
R1 ──> R2 (with C1)
R3, R4, R5, R6 ──> independent
T1..T6 ──> independent
X1..X7 ──> independent (they unblock the rest)
```

The critical path today is `C1` (the reference lowering): it unblocks the
typed ABI and the actor/store runtime. Everything else is parallelizable.

## 4. The lane matrix

Each lane owns its files; the matrix exists so two lanes never edit one
file.

| Lane | Owns | Items |
|---|---|---|
| L-store | `Morph/StoreEval.lean` | M5, M10, M13, M14 |
| L-actor | `Morph/ActorStore.lean`, `Morph/ActorProgress.lean` | M1, M2, M11, M12 |
| L-ocap | `Morph/Noninterference.lean`, the SecurityOCap spec | M3, M4 |
| L-memory | `Morph/Memory.lean`, `Morph/Proofs/Memory/` | M8, M9 |
| L-borrow | `Morph/Borrows.lean`, `Morph/BorrowHeap.lean` | M7 |
| L-codegen | `codegen/src/main.rs` | C1, C2, C3-C7, C12, C13 |
| L-runtime | `runtime/src/` | R1-R6 |
| L-corpus | `tests/codegen/`, `tests/` | C10, C11 |
| L-stdlib | the stdlib modules + the runtime symbols | ✅ C8 |
| L-dx | the editor/formatter/debugger crates | T1-T4 |
| L-docs | `docs/`, `LONGTERM_ROADMAP.md`, the site | T5, T6, X1-X7 |

A lane = a workstream, not an agent: one agent can run several lanes
sequentially, and several agents can share a lane only by splitting its
files further.

## 5. The scale model

The workshop's throughput is measured, not assumed:

- **Size points**: S = 1, M = 3, L = 6, XL = 12. The inventory above is
  roughly 150 points.
- **A lane's velocity**: the points merged per week, tracked in the
  telemetry.
- **The floor**: a week with zero merged items is a red week; the blocked
  count must be explained.
- **The first 90 days**: X1-X7 (the workshop's own tools), then the
  independent M and C items with the highest evidence-per-point: M4, M5,
  M7, M8, C3, C4, C10, R3, R4.
- **The long pole**: C1. It should start in the first week and run in its
  own lane until the store programs agree natively.

The workshop is "massive" when the lane count is bounded by the file
ownership, not by the agent count: add lanes by splitting surfaces (e.g.,
the stdlib into one lane per module), and keep every merge gated.

## 6. The operating protocols (X2-X7)

### X2 - The item ledger schema

Every inventory row is an item; the ledger is this document plus the
landing log. An item's status is one of:

| Status | Meaning | Where it lives |
|---|---|---|
| open | not started | the inventory table |
| in-progress | a lane holds it (one lane per item) | the resume block |
| landed | merged with its gates green | `docs/BUILD-FIRST-LEDGER.md` (the entry names the id) |
| blocked | cannot start; the reason is a dependency, never a date | the inventory row's "Depends on" or the resume block |

The ledger entry is the commit's ledger section: the slice, the evidence
(the gates that ran), the lesson. An item is never marked landed from
memory - only from a pushed commit.

### X3 - The gate matrix per lane

| Lane | Before merging |
|---|---|
| L-store, L-actor, L-ocap, L-memory, L-borrow | `lake build Morph` exit 0, 0 sorries, `lake build morph`, native, corpus |
| L-codegen, L-corpus, L-stdlib | `lake build morph`, native, corpus, `gen.py --check` |
| L-runtime | `cargo test -p morph-runtime`, the codegen differential |
| L-dx, L-docs | the build of what changed; `scripts/check-gates.sh` for links |

The full gates are cheap enough to run per merge; a lane that skips one
records why in its ledger entry.

### X4 - The merge queue and the conflict protocol

One lane merges at a time into `main`; before merging the lane rebases on
the current `main` and reruns its gate matrix. A red gate ejects the lane
back to its worktree - never a fixup commit on `main`. Two lanes that need
one file: the file moves to a single lane, or the lanes split it further
(the lane matrix is the authority). Concurrent agents' uncommitted files
are never committed or reverted by someone else's merge.

### X5 - The subagent dispatch protocol

A dispatch carries: the item id and its exact scope, the files the child
owns, the files it must not touch, the gates it must run, and the return
contract - a short report with the commit hash, the gate results, and the
next slice, never a transcript. The parent keeps the ledger; the child
keeps its worktree.

### X6 - The telemetry

Measured, not assumed, in §5's scale model: items landed per week, gate
pass rate (merges with all gates green over merges), the open `sorry`
count (must stay 0), and the blocked count (each block explained). A red
week is a week with zero landed items and a blocked count that no
dependency graph explains.

### X7 - The handoff protocol

A handoff is the resume block (§7) plus the tail of the ledger: what
landed, what is next, what is blocked and on what. It is written before
the context is lost - at the end of a session, before a restart, or when
a task is parked - and it is the first thing the next session reads.

## 7. The resume block (kept current)

- **In progress**: C1 — the HIR half CLOSED (the frame lemma by
  delegation) and the CLIF memory instructions LANDED (five call-shaped
  store instructions with keyword-token round trips, stepStore executing
  all five with the invariants lifted). The memory agreement
  lemmas LANDED (agree_alloc/load/store/free in ClifStore with EnvCorr —
  the MIR .loc id is the CLIF .int id; cast's value agreement deferred with
  the app worker). The driver imports LANDED
  (RUNTIME_BUILTINS += the five symbols; the compiled pipeline is
  store-ready at the ABI level). The remaining C1 slices: the
  store corpus rows and the typed cell (ADR-043's plan). The store corpus
  needs the statement runner to thread the store: the first attempt (the
  store riding in the env as a hidden binding, like the read log) fails
  structurally — the env is `List (String × Expr)` and a `Memory` is not
  an `Expr`. The next attempt adds a store parameter to `runStmts` (and
  `runProgram` seeds it with `Memory.empty`), with a `storeStep` intercept
  for ref-bearing expressions (`StoreEval.hasRef`) evaluating through
  `evalStore`. C1 CLOSED + THE TYPED CELL LANDED (2026-12-13): the store fragment
  lowers end to end — StoreLower.lean (AST→MIR), the memory calls in the
  named renderer (sig/fn decls + immediate materialization above maxReg),
  the Driver store branch gated on progHasRef, the MIR cast instruction
  (statement position, dead status destination), and the store corpus
  agrees natively 6/6 (store-native.sh: 5 agreement rows incl. cast, the
  freed-load refusal row — oracle stuck = native -1, the documented error
  channel). The typed cell (C2/M6): Memory.layoutOf is the one shared
  function, the oracle allocates the type's footprint, and agree_alloc
  dropped its one-byte hypothesis.
- - **Last landed item**: the X protocols (X2-X7, this section). Before
  them: R6 (the benchmark suite), C11 (the conformance suite), M2
  (progress on the store step), M1 (the D4 witness over the store), and
  earlier M4, M5, M9, M10, M11, M12, M13, M14; C3, C4, C10; R3/R4.
- **Next parallel batch**: M7 (the borrow checker), C1 (the reference
  lowering, the long pole), C5 (match at statement level), R5 (the FFI
  boundary - its file has concurrent work), T1-T6.
- **The long pole**: C1 (the reference lowering) - start it first.
- **Blocked on nothing**: the whole inventory above; the time-gated list is
  in §0.
- To resume: read this file, `docs/BUILD-FIRST-LEDGER.md`'s tail, and
  `git log --oneline -5`; pick the first item of the batch whose lane is
  free.
