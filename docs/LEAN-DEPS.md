# Lean dependencies

The Lean side of Morph is a Lake package. Its dependency set is pinned by
`lake-manifest.json` (committed, never regenerated silently) and declared
in `lakefile.lean`.

## Direct dependencies (lakefile.lean)

| Package | Pinned rev | Source | Role |
|---|---|---|---|
| mathlib | `a3a10db0e9d6` | leanprover-community/mathlib4 | tactics and library lemmas used by the proofs |
| aesop | `cb837cc26236` | JLimperg/aesop | proof search |
| batteries | `b25b36a7caf8` | leanprover-community/batteries | data structures and lemmas |
| importGraph | `8f497d55985a` | leanprover-community/import-graph | import graph tooling |

## Transitive dependencies

Pinned in `lake-manifest.json`: Cli `v4.27.0`, plausible `main`,
LeanSearchClient `main`, proofwidgets `v0.0.85`, Qq `master`. The branch
names are the upstream `inputRev`; the manifest commits are the actual
pins. Nothing here follows a branch at build time.

## Policy

- The toolchain is `leanprover/lean4:v4.27.0`, below the LEAN-PKG baseline
  v4.35.0 under a dated LP-2 exception in `AGENTS.md` (expires 2027-06-30).
- A dependency change is a PR that updates `lakefile.lean` or runs
  `lake update`, regenerates `lake-manifest.json`, and passes the full
  build plus the sorry gate.
- No new Lean dependency without an entry in this file.
- The olean cache is only reusable under an identical toolchain and
  manifest: CI cache keys include both.
