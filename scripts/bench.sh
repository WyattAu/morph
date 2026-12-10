#!/usr/bin/env bash
# The benchmark suite (workshop item R6): the proofs' build, the compiler
# over the corpus, and the runtime's test suite.
#
# Each benchmark runs N times and the report keeps the median wall-clock
# milliseconds - a build benchmark is noisy, so one run is never reported.
# Numbers are machine-specific; the point is the trend across commits.
#
# Usage: scripts/bench.sh [--runs N] [--out FILE]
set -uo pipefail

ROOT="$(cd "$(dirname "$0")/.." && pwd)"
cd "$ROOT" || exit 1

RUNS=3
OUT="$ROOT/.reports/bench/report.md"
while [ $# -gt 0 ]; do
    case "$1" in
        --runs) RUNS="$2"; shift 2 ;;
        --out) OUT="$2"; shift 2 ;;
        *) echo "unknown argument: $1" >&2; exit 2 ;;
    esac
done

MORPH="$ROOT/.lake/build/bin/morph"
export CARGO_TARGET_DIR="${CARGO_TARGET_DIR:-$HOME/.cache/cargo-target}"

now_ms() { date +%s%3N; }

# median NAME CMD...: run CMD RUNS times, echo the median milliseconds.
median() {
    local name="$1"
    shift
    local times=()
    local i t0 t1
    for i in $(seq "$RUNS"); do
        t0=$(now_ms)
        if ! "$@" >/dev/null 2>&1; then
            printf '%s failed: %s\n' "$name" "$*" >&2
            return 1
        fi
        t1=$(now_ms)
        times+=("$((t1 - t0))")
    done
    printf '%s\n' "${times[@]}" | sort -n |
        awk -v n="$RUNS" 'NR == int((n + 1) / 2) { print; exit }'
}

# The whole accepted corpus through `morph run` (the interpreter pass).
corpus_run() {
    local f _
    while IFS=$'\t' read -r f _; do
        case "$f" in \#*|"") continue ;; esac
        "$MORPH" run "tests/codegen/corpus/$f" </dev/null >/dev/null || return 1
    done < tests/codegen/manifest.tsv
}

# The whole accepted corpus through `morph build --codegen=cranelift`
# (the compiler pass), in a scratch copy so no artifact lands in the tree.
TMP="$(mktemp -d)"
trap 'rm -rf "$TMP"' EXIT
corpus_build() {
    cp tests/codegen/manifest.tsv "$TMP/" || return 1
    mkdir -p "$TMP/corpus" || return 1
    local f _
    while IFS=$'\t' read -r f _; do
        case "$f" in \#*|"") continue ;; esac
        cp "tests/codegen/corpus/$f" "$TMP/corpus/$f" || return 1
        "$MORPH" build --codegen=cranelift "$TMP/corpus/$f" >/dev/null 2>&1 || return 1
    done < tests/codegen/manifest.tsv
}

mkdir -p "$(dirname "$OUT")"
case "$OUT" in
    *.md) HTML="${OUT%.md}.html" ;;
    *) HTML="$OUT.html" ;;
esac

ROWS=()
row() { # row SURFACE NAME CMD...
    local surface="$1" name="$2"
    shift 2
    local ms
    ms=$(median "$name" "$@") || return 1
    ROWS+=("$surface|$name|$ms")
}

row proofs 'lake build Morph (incremental)' lake build Morph || exit 1
row proofs 'lake build morph (the CLI)' lake build morph || exit 1
row compiler 'morph run over the corpus' corpus_run || exit 1
row compiler 'morph build --codegen=cranelift over the corpus' corpus_build || exit 1
row runtime 'cargo test -p morph-runtime' cargo test -p morph-runtime --quiet || exit 1

COMMIT=$(git rev-parse --short HEAD)

{
    echo "# Morph benchmark report"
    echo
    echo "Commit: $COMMIT - $RUNS runs each, median wall-clock ms."
    echo
    echo "| Surface | Benchmark | Median ms |"
    echo "|---|---|---|"
    for r in "${ROWS[@]}"; do
        IFS='|' read -r surface name ms <<< "$r"
        printf '| %s | `%s` | %s |\n' "$surface" "$name" "$ms"
    done
} > "$OUT"

# The dashboard (T6): the same rows as a self-contained page, the bars
# scaled to the slowest benchmark.
MAX=$(printf '%s\n' "${ROWS[@]}" | cut -d'|' -f3 | sort -n | tail -1)
{
    cat <<HTML
<!DOCTYPE html>
<html lang="en">
<head>
  <meta charset="UTF-8">
  <meta name="viewport" content="width=device-width, initial-scale=1.0">
  <title>Morph benchmark dashboard</title>
  <style>
    body { font-family: system-ui, sans-serif; margin: 2rem auto; max-width: 60rem; padding: 0 1rem; }
    table { border-collapse: collapse; width: 100%; }
    th, td { text-align: left; padding: .4rem .6rem; border-bottom: 1px solid #ddd; }
    td.bar-cell { width: 50%; }
    .bar { background: #47a; color: #fff; padding: 0 .4rem; border-radius: 3px; white-space: nowrap; }
    .surface { color: #666; }
  </style>
</head>
<body>
  <h1>Morph benchmark dashboard</h1>
  <p>Commit <code>$COMMIT</code> &mdash; $RUNS runs each, median wall-clock ms.</p>
  <table>
    <tr><th>Surface</th><th>Benchmark</th><th>Median</th></tr>
HTML
    for r in "${ROWS[@]}"; do
        IFS='|' read -r surface name ms <<< "$r"
        width=$((ms * 100 / (MAX + 1)))
        printf '    <tr><td class="surface">%s</td><td>%s</td><td class="bar-cell"><span class="bar" style="width:%s%%">%s ms</span></td></tr>\n' \
            "$surface" "$name" "$width" "$ms"
    done
    cat <<HTML
  </table>
</body>
</html>
HTML
} > "$HTML"

cat "$OUT"
echo
echo "dashboard: $HTML"
