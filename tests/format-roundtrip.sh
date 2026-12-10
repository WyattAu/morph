#!/usr/bin/env bash
# The formatter's round-trip property (workshop item T2): for every corpus
# program that parses, `fmt` is idempotent (stable output) and preserves the
# program's meaning (the interpreter's value on the formatted text equals the
# value on the original).
#
# Usage: tests/format-roundtrip.sh [morph_bin]
set -u

ROOT=$(cd "$(dirname "$0")/.." && pwd)
BIN=${1:-"$ROOT/.lake/build/bin/morph"}
TMP=$(mktemp -d)
trap 'rm -rf "$TMP"' EXIT

total=0
skipped=0
bad=0

for f in "$ROOT"/tests/codegen/corpus/*.hum; do
    base=$(basename "$f")
    if ! "$BIN" fmt "$f" > "$TMP/$base.1" 2>/dev/null; then
        skipped=$((skipped + 1))
        continue
    fi
    "$BIN" fmt "$TMP/$base.1" > "$TMP/$base.2" 2>/dev/null
    total=$((total + 1))
    if ! cmp -s "$TMP/$base.1" "$TMP/$base.2"; then
        bad=$((bad + 1))
        echo "NOT IDEMPOTENT: $base"
        continue
    fi
    v0=$("$BIN" run "$f" </dev/null 2>&1)
    v1=$("$BIN" run "$TMP/$base.1" </dev/null 2>&1)
    if [ "$v0" != "$v1" ]; then
        bad=$((bad + 1))
        echo "MEANING CHANGED: $base ($v0 -> $v1)"
    fi
done

if [ "$bad" -eq 0 ]; then
    echo "$total/$total formatted programs stable, $skipped unparseable skipped"
    exit 0
fi
echo "$bad failure(s) over $total programs"
exit 1
