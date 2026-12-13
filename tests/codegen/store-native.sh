# Usage: tests/codegen/store-native.sh [morph_clif_bin] [morph_bin]
#
# ADR-043 slice 5: the store corpus's native differential.
#
#   .hum --morph build--> .clif --morph-clif--> .o --cc--> native -> stdout
#                                                                    |
#   .hum --morph run --store---------------------------------> value
#
# The Lean oracle is `run --store` (`runProgramStore`: the verified
# `evalStore` over the `Memory` authority, ADR-039); the artifact's
# `morph_ref_*` calls (runtime/src/store_ffi.rs) must produce the same
# results. Three row kinds:
#   * agreement rows (store-manifest.tsv): both sides print the value;
#   * the freed-load row: the oracle is *stuck* (exit != 0) and the
#     native side prints the ABI's refusal encoding (-1) — the documented
#     error channel (the `load` agreement lemma's `none` case), not a
#     silent divergence;
#   * the cast row: oracle-only until the MIR cast instruction lands
#     (the store lowering refuses `refCast`, so `morph build` rejects it).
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
# imports (morph_print_*, morph_ref_*) resolve.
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

# --- agreement rows: oracle value == manifest value == native value ---
while IFS=$'\t' read -r file want; do
  case "$file" in \#*|"") continue ;; esac
  total=$((total + 1))
  cp "$DIR/corpus/$file" "$TMP/$file"

  got_oracle=$("$LEAN_BIN" run --store "$TMP/$file" </dev/null 2>/dev/null)
  if [ "$got_oracle" != "$want" ]; then
    bad=$((bad + 1)); echo "MISMATCH $file: oracle printed '$got_oracle', manifest says '$want'"
    continue
  fi

  if ! "$LEAN_BIN" build --codegen=cranelift "$TMP/$file" >/dev/null 2>&1; then
    bad=$((bad + 1)); echo "MISMATCH $file: morph build rejected it"
    continue
  fi
  if ! "$CLIF_BIN" "$TMP/${file%.hum}.clif" >/dev/null 2>&1; then
    bad=$((bad + 1)); echo "MISMATCH $file: morph-clif failed on the artifact"
    continue
  fi
  exe="$TMP/${file%.hum}-native"
  got_native=$("$exe" </dev/null 2>/dev/null)
  if [ "$got_native" != "$want" ]; then
    bad=$((bad + 1)); echo "MISMATCH $file: native printed '$got_native', lean says '$want'"
    continue
  fi
  echo "ok       $file: native $got_native = lean $got_oracle"
done < "$DIR/store-manifest.tsv"

# --- the freed-load row: oracle stuck, native -1 (the error channel) ---
total=$((total + 1))
f="$DIR/corpus/store_freed.hum"
cp "$f" "$TMP/store_freed.hum"
if "$LEAN_BIN" run --store "$TMP/store_freed.hum" </dev/null >/dev/null 2>&1; then
  bad=$((bad + 1)); echo "MISMATCH store_freed.hum: oracle should be stuck (load of a freed ref)"
fi
"$LEAN_BIN" build --codegen=cranelift "$TMP/store_freed.hum" >/dev/null 2>&1 \
  && "$CLIF_BIN" "$TMP/store_freed.clif" >/dev/null 2>&1
got=$(("$TMP/store_freed-native" </dev/null 2>/dev/null) || echo "?")
if [ "$got" != "-1" ]; then
  bad=$((bad + 1)); echo "MISMATCH store_freed.hum: native should print the refusal -1, got '$got'"
else
  echo "ok       store_freed.hum: oracle stuck = native -1 (refusal)"
fi

# --- the cast row: oracle-only until the MIR cast instruction lands ---
total=$((total + 1))
cp "$DIR/corpus/store_cast.hum" "$TMP/store_cast.hum"
got=$("$LEAN_BIN" run --store "$TMP/store_cast.hum" </dev/null 2>/dev/null)
if [ "$got" != "0" ]; then
  bad=$((bad + 1)); echo "MISMATCH store_cast.hum: oracle printed '$got', expected 0"
elif "$LEAN_BIN" build --codegen=cranelift "$TMP/store_cast.hum" >/dev/null 2>&1; then
  bad=$((bad + 1)); echo "MISMATCH store_cast.hum: build should refuse casts (no MIR cast yet)"
else
  echo "ok       store_cast.hum: oracle 0; build refuses (no MIR cast yet)"
fi

echo "---"
echo "$((total - bad))/$total store rows agree"
[ "$bad" -eq 0 ]
