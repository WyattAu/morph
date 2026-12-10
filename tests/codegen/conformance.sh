#!/usr/bin/env bash
# The conformance suite v1 (workshop item C11): the corpus as a public
# artifact. Runs the Lean-side oracle over every accepted and rejected case
# and writes the machine-readable report.
#
# Usage: tests/codegen/conformance.sh [report.json] [--bin PATH]
set -u
ROOT=$(cd "$(dirname "$0")/../.." && pwd)
REPORT=${1:-"$ROOT/tests/codegen/conformance.json"}
shift || true
exec python3 "$ROOT/tests/codegen/gen.py" --check --report "$REPORT" "$@"
