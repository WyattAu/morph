#!/usr/bin/env bash
# Build and validate the static site (workshop item T5).
#
# Regenerates the API reference from the Lean tree and checks that every
# internal link of site/**/*.html resolves. Exit 0 means the site is
# consistent as committed (GitHub Pages deploys site/ verbatim).
set -uo pipefail
ROOT="$(cd "$(dirname "$0")/.." && pwd)"
cd "$ROOT" || exit 1

python3 scripts/gen-site-api.py || exit 1
python3 scripts/check-site-links.py
