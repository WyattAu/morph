# The proof loop

Lean runs only on hosting01 (fleet rule). The loop, codified in
`scripts/proof-loop.sh`:

1. **Edit locally**, verify the write (the dev tree flaps).
2. **Run** `scripts/proof-loop.sh <file-or-target>`: it scp's the file,
   starts the build detached (it survives ssh drops and session
   restarts), waits for the EXIT marker, and prints the errors.
3. **Commit the green state immediately** to the working branch, push.
   Never leave an uncommitted proof edit across a session boundary.

## The pitfalls (each cost a session; the script encodes them)

| Pitfall | Rule |
|---|---|
| The ssh identity agent dies on server restart | Always `-i <key> -o IdentityAgent=none` |
| Piping through `timeout`/`grep` swallows the exit code | Never pipe the build; the EXIT marker is written by the shell |
| A "hang" may be a stale-olean dependency rebuild | `lake build <Target>` (content-correct) when dependencies matter; `lake env lean` for a leaf file |
| lean-direct's error format differs from lake's | Match `: error`, not `^error` (lean prints `FILE:LINE: error:`) |
| Elaboration is not always deterministic | Rerun once before diagnosing a failure |
| WF equation ambiguity | Overlapping arms (a specific constructor arm + a catch-all) make `simp only [def]` pick either equation. Use named helper lemmas proved via `rw [def.eq_def …]`; never `simp [recursiveDef]` on symbolic recursive args; keep the WF and structural equation sets in separate `simp only` calls |
| `#check` of a WF equation lemma mid-module | Hangs elaboration. Don't |
| Concrete vs symbolic fuel | Concrete fuel reduces by `rfl`; symbolic `fuel + 1` needs `show`-to-`Nat.succ` or the equations by simp |

The full WF proof-conventions section lives in
`docs/BUILD-FIRST-LEDGER.md` ("Proof conventions: the WF section").

## The shared-machine discipline

hosting01 is a shared R730 (docker01's tenant-prod runs on it): check
`free -g` before memory-heavy builds; keep jobs detached with logs;
never mass-freeze processes by nice class (fleet rule) — use
`ionice -c3` for low-impact background work.
