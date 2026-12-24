#!/usr/bin/env python3
"""check-import-boundaries: Morph's local Lean import-boundary gate.

The vendored graph tool measures the DAG; this wrapper turns the
invariants Morph currently satisfies into a blocking CI check:

  * the internal import graph is acyclic;
  * non-proof, non-test modules never import proof modules (LP-9);
  * no Morph.Specs module can reach a proof module, even transitively;
  * test modules are leaves: nothing outside Morph.Tests imports them,
    and proofs never import tests (LP-15);
  * nobody imports a package umbrella root (`Morph`, `Morph.Tests`, or
    a bare external `Mathlib`);
  * no module exceeds the direct internal fan-out budget.

Known LP-11 debt is reported as advisory by default: proof aggregators
imported by other proofs, cross-domain proof imports, and very small
modules with unusually wide fan-out. `--strict` promotes advisories to
failures once the aggregator unwind lands.

Exit codes: 0 clean, 1 findings, 2 usage error.
"""

from __future__ import annotations

import argparse
import importlib.util
import json
import sys
from collections import deque
from pathlib import Path


def load_graph_tool() -> object:
    path = Path(__file__).with_name("lean-import-graph.py")
    spec = importlib.util.spec_from_file_location("lean_import_graph", path)
    if spec is None or spec.loader is None:
        raise SystemExit(f"check-import-boundaries: cannot load {path}")
    module = importlib.util.module_from_spec(spec)
    spec.loader.exec_module(module)
    return module


def is_test(module: str) -> bool:
    return any(p.lower() in {"test", "tests"} for p in module.split(".")[:-1])


def is_spec(module: str) -> bool:
    return module == "Morph.Specs" or module.startswith("Morph.Specs.")


def proof_domain(module: str) -> str:
    parts = module.split(".")
    for i, part in enumerate(parts[:-1]):
        if part.lower() == "proofs":
            return parts[i + 1] if i + 1 < len(parts) - 1 else "root"
    return "root"


def find_proof_path(graph: dict, start: str, proofs: set[str]) -> list[str]:
    parents: dict[str, str | None] = {start: None}
    queue = deque([start])
    while queue:
        module = queue.popleft()
        if module in proofs:
            path = []
            while module is not None:
                path.append(module)
                module = parents[module]
            return list(reversed(path))
        for target in sorted(graph["imports"].get(module, [])):
            if target not in parents:
                parents[target] = module
                queue.append(target)
    return [start]


def ancestors_of(graph: dict, targets: set[str]) -> set[str]:
    seen = set(targets)
    queue = deque(targets)
    while queue:
        module = queue.popleft()
        for importer in graph["importers"].get(module, []):
            if importer not in seen:
                seen.add(importer)
                queue.append(importer)
    return seen


def examples(edges: list[tuple[str, str]], limit: int = 3) -> str:
    return ", ".join(f"{src} -> {dst}" for src, dst in edges[:limit])


def main() -> int:
    ap = argparse.ArgumentParser(description="Morph import-boundary gate")
    ap.add_argument("--pkg", default=".", help="Lean package directory")
    ap.add_argument("--max-direct-imports", type=int, default=25,
                    help="blocking internal fan-out budget (default 25)")
    ap.add_argument("--strict", action="store_true",
                    help="promote LP-11 advisories to failures")
    ap.add_argument("--json", action="store_true")
    ap.add_argument("--top", type=int, default=10,
                    help="widest direct-import modules to report")
    args = ap.parse_args()

    pkg = Path(args.pkg).resolve()
    if not pkg.is_dir():
        print(f"check-import-boundaries: not a directory: {pkg}", file=sys.stderr)
        return 2

    tool = load_graph_tool()
    src, files = tool.discover(pkg)
    if not files:
        print(f"check-import-boundaries: no Lean files under {src}", file=sys.stderr)
        return 2
    graph = tool.build_graph(src, files)

    # The generic graph discovery also sees lakefile.lean as a pseudo-module;
    # Lake package modules are Morph.* plus the executable root Main.
    for bogus in ("lakefile",):
        graph["modules"].pop(bogus, None)
        graph["imports"].pop(bogus, None)
        graph["external"].pop(bogus, None)
        graph["importers"].pop(bogus, None)
    for targets in graph["importers"].values():
        if "lakefile" in targets:
            targets.remove("lakefile")

    modules = graph["modules"]
    imports = graph["imports"]
    importers = graph["importers"]
    is_proof = tool.is_proof
    proofs = {m for m in imports if is_proof(m)}

    blocking: list[str] = []

    cycle_list = tool.cycles(graph)
    if cycle_list:
        blocking.append(
            f"{len(cycle_list)} import cycle(s): "
            + "; ".join(" -> ".join(c) for c in cycle_list[:3]))

    prod_to_proof = [(s, t) for s, ts in imports.items() for t in ts
                     if is_proof(t) and not is_proof(s) and not is_test(s)]
    if prod_to_proof:
        blocking.append(
            f"{len(prod_to_proof)} non-proof imports of proof modules (LP-9; "
            f"e.g. {examples(prod_to_proof)})")

    can_reach_proof = ancestors_of(graph, proofs)
    spec_to_proof = sorted(m for m in imports if is_spec(m) and m in can_reach_proof)
    if spec_to_proof:
        paths = [" -> ".join(find_proof_path(graph, m, proofs))
                 for m in spec_to_proof[:3]]
        blocking.append(
            f"{len(spec_to_proof)} spec module(s) reach a proof module "
            f"(e.g. {'; '.join(paths)})")

    imports_of_tests = [(s, t) for s, ts in imports.items() for t in ts
                        if is_test(t) and not is_test(s)]
    if imports_of_tests:
        blocking.append(
            f"{len(imports_of_tests)} imports of test modules by non-tests "
            f"(LP-15; e.g. {examples(imports_of_tests)})")

    proof_to_tests = [(s, t) for s, ts in imports.items() for t in ts
                      if is_proof(s) and is_test(t)]
    if proof_to_tests:
        blocking.append(
            f"{len(proof_to_tests)} proof imports of test modules (LP-15; "
            f"e.g. {examples(proof_to_tests)})")

    umbrella_edges = [(s, t) for s, ts in imports.items() for t in ts
                      if t in {"Morph", "Morph.Tests"} and s != t]
    umbrella_edges += [(s, "Mathlib") for s, ts in graph["external"].items()
                       if "Mathlib" in ts]
    if umbrella_edges:
        blocking.append(
            f"{len(umbrella_edges)} umbrella imports (LP-11; "
            f"e.g. {examples(sorted(umbrella_edges))})")

    over_fanout = {m: len(ts) for m, ts in imports.items()
                   if len(ts) > args.max_direct_imports}
    if over_fanout:
        worst = max(over_fanout, key=over_fanout.get)
        blocking.append(
            f"{len(over_fanout)} modules over {args.max_direct_imports} direct "
            f"internal imports (worst {worst} {over_fanout[worst]})")

    advisories: list[str] = []
    aggregators = [m for m in imports
                   if is_proof(m)
                   and sum(1 for t in imports[m] if is_proof(t)) >= 5]
    agg_edges = [(s, a) for a in aggregators
                 for s in importers.get(a, []) if is_proof(s)]
    if agg_edges:
        advisories.append(
            f"{len(agg_edges)} proof imports of aggregator modules "
            f"(LP-11 debt; e.g. {examples(sorted(agg_edges))})")

    cross_domain = [(s, t) for s, ts in imports.items() for t in ts
                    if is_proof(s) and is_proof(t)
                    and proof_domain(s) != proof_domain(t)]
    if cross_domain:
        advisories.append(
            f"{len(cross_domain)} cross-domain proof imports (LP-11 debt; "
            f"e.g. {examples(sorted(cross_domain))})")

    lines = {m: tool.line_count(p) for m, p in modules.items()}
    stub_hubs = [(len(ts), lines[m], m) for m, ts in imports.items()
                 if lines[m] <= 50 and len(ts) >= 10]
    if stub_hubs:
        stub_hubs.sort(reverse=True)
        ex = ", ".join(f"{m} ({n} lines, {c} imports)"
                       for c, n, m in stub_hubs[:3])
        advisories.append(
            f"{len(stub_hubs)} tiny modules with wide fan-out (LP-11 debt; "
            f"e.g. {ex})")

    widest = sorted(
        ({"module": m, "direct_imports": len(ts), "fan_in": len(importers.get(m, [])),
          "lines": lines[m], "proof": is_proof(m)}
         for m, ts in imports.items()),
        key=lambda r: (-r["direct_imports"], -r["fan_in"], r["module"]),
    )[:args.top]

    failed = bool(blocking) or (args.strict and bool(advisories))
    result = {
        "package": pkg.name,
        "modules": len(modules),
        "internal_edges": sum(len(v) for v in imports.values()),
        "blocking": blocking,
        "advisories": advisories,
        "strict": args.strict,
        "widest": widest,
    }

    if args.json:
        print(json.dumps(result, indent=2, sort_keys=True))
    else:
        print(f"import-boundaries: {len(modules)} modules, "
              f"{result['internal_edges']} internal edges")
        for finding in blocking:
            print(f"  ✗ {finding}")
        for note in advisories:
            mark = "✗" if args.strict else "!"
            print(f"  {mark} advisory: {note}")
        print("  widest direct fan-out:")
        for row in widest:
            tag = " proof" if row["proof"] else ""
            print(f"    {row['module']:<50} imports {row['direct_imports']:>3}  "
                  f"fan-in {row['fan_in']:>3}  {row['lines']:>5} lines{tag}")
        if failed:
            print("check-import-boundaries: FAILED")
        elif advisories:
            print(f"check-import-boundaries: clean ({len(advisories)} advisories)")
        else:
            print("check-import-boundaries: clean")
    return 1 if failed else 0


if __name__ == "__main__":
    sys.exit(main())
