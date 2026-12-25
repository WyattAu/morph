# Usage: tests/codegen/native.sh [morph_clif_bin] [morph_bin]
#
# The stage B differential (item B8), over the accepted corpus:
#
#   .hum --morph build--> .clif --morph-clif--> .o --cc--> native -> stdout
#                                                                    |
#   .hum --morph run------------------------------------------> value
#
# The Lean value is the oracle: it is recorded in manifest.tsv, produced by the
# verified evaluator, and compared against what the *native* program prints. Any
# mismatch is a divergence between the proved-relative pipeline and the trusted
# Cranelift path, which is the one thing this stage can measure.
set -u

ROOT=$(cd "$(dirname "$0")/../.." && pwd)
DIR=$(cd "$(dirname "$0")" && pwd)
LEAN_BIN=${2:-"$ROOT/.lake/build/bin/morph"}

if [ $# -ge 1 ]; then
  CLIF_BIN=$1
else
  TGT=$(cd "$ROOT" && cargo metadata --format-version 1 --no-deps 2>/dev/null |
    sed -n 's/.*"target_directory": *"\([^"]*\)".*/\1/p')
  CLIF_BIN="$TGT/debug/morph-clif"
fi

if [ ! -x "$CLIF_BIN" ]; then
  echo "no morph-clif at $CLIF_BIN (cargo build -p morph-codegen)" >&2
  exit 1
fi

# The runtime staticlib: the driver links it so the emitted CLIF's builtin
# imports (morph_print_*) resolve. Built on demand next to morph-clif's own
# target dir; MORPH_RUNTIME_LIB is the path the driver links.
export MORPH_RUNTIME_LIB="$TGT/debug/libmorph_runtime.a"
if [ ! -f "$MORPH_RUNTIME_LIB" ]; then
  (cd "$ROOT/runtime" && cargo build -q) || { echo "cannot build morph-runtime" >&2; exit 1; }
fi
if [ ! -f "$MORPH_RUNTIME_LIB" ]; then
  echo "no morph-runtime staticlib at $MORPH_RUNTIME_LIB" >&2
  exit 1
fi

TMP=$(mktemp -d)
trap 'rm -rf "$TMP"' EXIT

total=0
bad=0

fail_case() {
  bad=$((bad + 1))
  echo "MISMATCH $1: $2"
  echo "  replay: ONLY=$1 bash tests/codegen/native.sh"
}

while IFS=$'\t' read -r file want; do
  case "$file" in \#*|"") continue ;; esac
  if [ -n "${ONLY:-}" ] && [ "$file" != "$ONLY" ]; then continue; fi
  total=$((total + 1))
  cp "$DIR/corpus/$file" "$TMP/$file"

  if ! "$LEAN_BIN" build --codegen=cranelift "$TMP/$file" >/dev/null 2>&1; then
    fail_case "$file" "morph build rejected it"; continue
  fi
  if ! "$CLIF_BIN" "$TMP/${file%.hum}.clif" >/dev/null 2>&1; then
    fail_case "$file" "morph-clif failed on the artifact"; continue
  fi
  exe="$TMP/${file%.hum}-native"
  if [ ! -x "$exe" ]; then
    fail_case "$file" "no native executable"; continue
  fi
  got=$("$exe" < /dev/null)
  # `want` encodes newlines as the two characters \n (print programs print
  # more than the final value); %b decodes them.
  want_dec=$(printf '%b' "$want")
  if [ "$got" != "$want_dec" ]; then
    fail_case "$file" "native printed '$got', lean says '$want_dec'"
    continue
  fi
  echo "ok       $file: native $got = lean $want"
done < "$DIR/manifest.tsv"

echo "---"
echo "$((total - bad))/$total programs agree natively"
[ "$bad" -eq 0 ]
