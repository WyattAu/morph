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
{
    echo "# Morph benchmark report"
    echo
    echo "Commit: \`$(git rev-parse --short HEAD)\` - $RUNS runs each, median wall-clock ms."
    echo
    echo "| Surface | Benchmark | Median ms |"
    echo "|---|---|---|"
    printf '| proofs | `lake build Morph` (incremental) | %s |\n' \
        "$(median proofs lake build Morph)"
    printf '| proofs | `lake build morph` (the CLI) | %s |\n' \
        "$(median proofs-cli lake build morph)"
    printf '| compiler | `morph run` over the corpus | %s |\n' \
        "$(median compiler-run corpus_run)"
    printf '| compiler | `morph build --codegen=cranelift` over the corpus | %s |\n' \
        "$(median compiler-build corpus_build)"
    printf '| runtime | `cargo test -p morph-runtime` | %s |\n' \
        "$(median runtime cargo test -p morph-runtime --quiet)"
} > "$OUT"

cat "$OUT"
