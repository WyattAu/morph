# LSP v1 — the Y2 toolchain-UX plan

> The Year-2 H1 item from `docs/FIVE-YEAR-ROADMAP.md` ("LSP v1:
> hover/go-to/errors off the total pipeline"), with the
> generation-friendliness criteria and the external comparison's
> findings folded in. Design-first: nothing here is implemented; each
> item lands as its own gated slice.

## State at this writing

T1 landed the working LSP (diagnostics, hover, go-to-definition;
demonstrated in a real Neovim session — `docs/LSP-DEMO.md`). It runs
off the Lean pipeline's diagnostics. What follows promotes it from
"works" to "v1".

## V1 scope (the promotion slice)

1. **Proof-obligation UX** (from `docs/RATTLE-ANALYSIS.md`): the best
   published answer to can't-read-proofs is "the build prints each open
   goal with what is known at that point". For morph's Lean surface:
   the LSP hover on a theorem name shows its statement, type, and the
   count of downstream dependents; the diagnostics for a failed proof
   include the tactic state's residual goal, not just the error line.
   Acceptance: hovering any theorem in `Morph/` shows statement +
   dependents; a deliberately broken proof shows the residual goal.
2. **Errors off the total pipeline**: every diagnostic carries
   code + span + violated predicate — the Y2 generation-friendliness
   criterion ("every refusal/error is a stable machine-parseable
   value"). Acceptance: the diagnostics JSON round-trips (already
   demonstrated) and every error has a stable code string.
3. **fmt/doc as defaults**: `morph fmt` canonicalization and
   `morph doc` promoted from flags to defaults in the CLI surface
   (the roadmap item), with the doc-comment source-span limitation
   (§4 of the audit packet) recorded as the known gap.
4. **The serialized AST**: the stable machine form for tooling,
   specified alongside v1 — the emitter-grammar half of the
   generation-friendliness criteria.

## The proof-loop ergonomics (the agent-first checklist)

AnTT's design rules, validated at scale by Rattle, mapped to morph's
own loop:

- **Declaration-level caching**: Lean's elaboration is re-run per
  build; the hosting01 round-trip is morph's throughput bottleneck.
  Investigate Lean's incremental reuse (or the lean-lsp MCP server for
  fast goal-state feedback — the pattern clawdius proofs already use —
  with `lake build` as the final gate only).
- **No mutable tactic state**: morph's proof style already avoids
  interactive tactic-state mutation (the proofs are self-contained
  scripts); keep it as a written convention.
- **Predictable solvers over clever ones**: the `omega`/`simp`
  boundaries are already written down per-slice in the ledger; the
  convention generalizes.

## Non-goals

- User-program verification surfaces (contracts/obligations for user
  code) — refused for 1.x per `docs/RATTLE-ANALYSIS.md`'s cost
  estimate; revisit only after the 1.0 pilots.
- Bytes-level or timing diagnostics — no gate consumes them (Year-5
  scope at the earliest).
