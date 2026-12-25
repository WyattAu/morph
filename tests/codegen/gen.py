#!/usr/bin/env python3
"""The differential corpus generator (workshop item C10).

Two jobs:

  refresh  rewrite the measured column of `manifest.tsv` (the value
           `morph run` prints) and `rejects.tsv` (the exact stderr of
           `morph build`) from the binary, so an expectation is never
           hand-guessed.
  check    verify the recorded columns still match the binary, that every
           corpus file is attributed to a feature, and that every feature
           in `features.tsv` has at least one case.

Usage: gen.py [--check] [--bin PATH] [--report PATH]

`--report PATH` writes the machine-readable conformance report (the
corpus as a public artifact, workshop item C11).

The binary defaults to `.lake/build/bin/morph`; `check.sh`/`native.sh`
remain the full gates (this script does not compile or run artifacts).
"""

import argparse
import os
import json
import subprocess
import sys
from pathlib import Path

HERE = Path(__file__).resolve().parent
MANIFEST = HERE / "manifest.tsv"
REJECTS = HERE / "rejects.tsv"
FEATURES = HERE / "features.tsv"


def read_tsv(path):
    """Rows of (file, want), comments and blank lines kept aside."""
    rows, comments = [], []
    for line in path.read_text().splitlines():
        if not line:
            continue
        if line.startswith("#"):
            comments.append(line)
            continue
        f, _, want = line.partition("\t")
        rows.append((f, want))
    return rows, comments


def write_tsv(path, rows, comments):
    lines = comments + [f"{f}\t{w}" for f, w in rows]
    path.write_text("\n".join(lines) + "\n")


def decode(want):
    """The recorded column encodes newlines as the two characters \\n."""
    return want.replace("\\n", "\n")


def run_accept(binary, file):
    p = subprocess.run(
        [binary, "run", str(HERE / "corpus" / file)],
        stdin=subprocess.DEVNULL, capture_output=True, text=True,
    )
    return p.returncode, (p.stdout + p.stderr).rstrip("\n")


def run_reject(binary, file):
    p = subprocess.run(
        [binary, "build", "--codegen=cranelift", str(HERE / "rejects" / file)],
        stdin=subprocess.DEVNULL, capture_output=True, text=True,
    )
    return p.returncode, p.stderr.rstrip("\n")


def main():
    ap = argparse.ArgumentParser()
    ap.add_argument("--check", action="store_true",
                    help="verify instead of rewriting")
    ap.add_argument("--bin", default=str(HERE.parent.parent / ".lake" / "build" / "bin" / "morph"))
    ap.add_argument("--report", default=None,
                    help="write the conformance report as JSON to this path")
    args = ap.parse_args()

    binary = args.bin
    bad = 0
    cases = []

    # 1. the accepted corpus: `morph run` must print the recorded value
    rows, comments = read_tsv(MANIFEST)
    new_rows = []
    only = os.environ.get("ONLY", "")
    for f, want in rows:
        if only and f != only:
            new_rows.append((f, want)); continue
        code, got = run_accept(binary, f)
        ok = code == 0 and got == decode(want)
        if not ok:
            bad += 1
            print(f"MISMATCH corpus/{f}: run printed {got!r}, want {decode(want)!r}")
            print(f"  replay: ONLY={f} bash tests/codegen/conformance.sh")
        new_rows.append((f, want if ok else got.replace("\n", "\\n")))
        cases.append({"file": f"corpus/{f}", "kind": "accept", "ok": ok})
    if not args.check and new_rows != rows:
        write_tsv(MANIFEST, new_rows, comments)

    # 2. the rejects: `morph build` must fail with the recorded message
    rows, comments = read_tsv(REJECTS)
    new_rows = []
    for f, want in rows:
        if only and f != only:
            new_rows.append((f, want)); continue
        code, got = run_reject(binary, f)
        ok = code == 1 and got == want
        if not ok:
            bad += 1
            print(f"MISMATCH rejects/{f}: exit {code}, stderr {got!r}, want {want!r}")
            print(f"  replay: ONLY={f} bash tests/codegen/conformance.sh")
        new_rows.append((f, want if ok else got))
        cases.append({"file": f"rejects/{f}", "kind": "reject", "ok": ok})
    if not args.check and new_rows != rows:
        write_tsv(REJECTS, new_rows, comments)

    # 3. the feature map: every corpus file attributed, every feature covered
    listed = {f for f, _ in read_tsv(MANIFEST)[0]}
    features, _ = read_tsv(FEATURES)
    by_feature = {}
    for feat, files in features:
        by_feature.setdefault(feat, []).extend(x for x in files.split(",") if x)
    attributed = {f for files in by_feature.values() for f in files}
    for f in sorted(listed - attributed):
        bad += 1
        print(f"UNATTRIBUTED corpus/{f}: no feature in features.tsv")
    for f in sorted(attributed - listed):
        bad += 1
        print(f"STALE features.tsv: {f} is not a manifest case")
    for feat, files in sorted(by_feature.items()):
        if not files:
            bad += 1
            print(f"EMPTY feature {feat}: no case")

    total = len(cases) if only else len(read_tsv(MANIFEST)[0]) + len(read_tsv(REJECTS)[0])

    if args.report:
        commit = subprocess.run(
            ["git", "rev-parse", "HEAD"], cwd=HERE, capture_output=True,
            text=True, check=False,
        ).stdout.strip()
        attributed = {}
        for feat, files in sorted(by_feature.items()):
            attributed[feat] = files
        report = {
            "format": "morph.conformance/1",
            "commit": commit,
            "binary": str(binary),
            "totals": {
                "accept": len(read_tsv(MANIFEST)[0]),
                "reject": len(read_tsv(REJECTS)[0]),
                "features": len(by_feature),
                "mismatches": bad,
            },
            "features": attributed,
            "cases": cases,
        }
        Path(args.report).write_text(json.dumps(report, indent=2, sort_keys=True) + "\n")
        print(f"report written to {args.report}")

    if args.check:
        if bad:
            print(f"{bad} mismatch(es) over {total} cases")
            return 1
        print(f"{total}/{total} cases agree, {len(by_feature)} features covered")
        return 0
    print(f"refreshed {total} cases, {len(by_feature)} features covered")
    return 0


if __name__ == "__main__":
    sys.exit(main())
