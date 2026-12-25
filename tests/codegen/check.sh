# Usage: tests/codegen/check.sh [morph_bin]
#
# Accept: `morph run` prints the manifest value, `morph build --codegen=cranelift`
# exits 0, writes the artifact, and the artifact never returns the prologue's
# register (loop 151: `v0` is undefined in the text).
#
# Reject: `morph build` exits 1, prints exactly the recorded message, and writes
# no artifact.
set -u

ROOT=$(cd "$(dirname "$0")/../.." && pwd)
BIN=${1:-"$ROOT/.lake/build/bin/morph"}
DIR=$(cd "$(dirname "$0")" && pwd)
TMP=$(mktemp -d)
trap 'rm -rf "$TMP"' EXIT

total=0
bad=0

fail() {
  bad=$((bad + 1))
  echo "MISMATCH $1: $2"
  echo "  replay: ONLY=$3 bash tests/codegen/check.sh"
}

while IFS=$'\t' read -r file want; do
  case "$file" in \#*|"") continue ;; esac
  if [ -n "${ONLY:-}" ] && [ "$file" != "$ONLY" ]; then continue; fi
  total=$((total + 1))
  cp "$DIR/corpus/$file" "$TMP/$file"
  got=$("$BIN" run "$TMP/$file" < /dev/null 2>&1)
  # `want` encodes newlines as the two characters \n (print programs print
  # more than the final value); %b decodes them.
  want_dec=$(printf '%b' "$want")
  if [ $? -ne 0 ] || [ "$got" != "$want_dec" ]; then
    fail "corpus/$file" "run printed '$got', want '$want'" "$file"
    continue
  fi
  if ! "$BIN" build --codegen=cranelift "$TMP/$file" >/dev/null 2>&1; then
    fail "corpus/$file" "build rejected an in-subset program" "$file"
    continue
  fi
  af="$TMP/${file%.hum}.clif"
  if [ ! -f "$af" ]; then
    fail "corpus/$file" "build exited 0 but wrote no artifact" "$file"
    continue
  fi
  if grep -q 'return v0' "$af"; then
    fail "corpus/$file" "artifact returns v0, which no instruction defines" "$file"
    continue
  fi
  echo "ok       corpus/$file: $want"
done < "$DIR/manifest.tsv"

while IFS=$'\t' read -r file want; do
  case "$file" in \#*|"") continue ;; esac
  if [ -n "${ONLY:-}" ] && [ "$file" != "$ONLY" ]; then continue; fi
  total=$((total + 1))
  cp "$DIR/rejects/$file" "$TMP/$file"
  got=$("$BIN" build --codegen=cranelift "$TMP/$file" 2>&1 >/dev/null)
  if [ $? -ne 1 ]; then
    fail "rejects/$file" "expected exit 1" "$file"
    continue
  fi
  if [ "$got" != "$want" ]; then
    fail "rejects/$file" "printed '$got', want '$want'" "$file"
    continue
  fi
  if [ -f "$TMP/${file%.hum}.clif" ]; then
    fail "rejects/$file" "wrote an artifact while rejecting" "$file"
    continue
  fi
  echo "ok       rejects/$file: rejected with the recorded message"
done < "$DIR/rejects.tsv"

echo "---"
echo "$((total - bad))/$total cases match the corpus"
[ "$bad" -eq 0 ]
