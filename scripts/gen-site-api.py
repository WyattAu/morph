#!/usr/bin/env python3
"""Generate the API reference page (site/docs/api.html) from the Lean tree.

Every `Morph/**/*.lean` module's first `/-! ... -/` doc block becomes one row:
the module name, its `# Title` heading when present, and the first prose line
as the summary. Test modules are listed last, under their own heading.

Usage: gen-site-api.py [--out PATH]
"""

import argparse
import html
import re
from pathlib import Path

ROOT = Path(__file__).resolve().parent.parent
DEFAULT_OUT = ROOT / "site" / "docs" / "api.html"

DOC_RE = re.compile(r"/-!(.*?)-/", re.S)


def module_of(path):
    rel = path.relative_to(ROOT)
    return ".".join(rel.with_suffix("").parts)


def doc_of(path):
    """(title, summary) from the module's first doc block."""
    text = path.read_text(encoding="utf-8", errors="replace")
    m = DOC_RE.search(text)
    if not m:
        return None, None
    lines = [ln.strip() for ln in m.group(1).splitlines()]
    title = None
    summary = None
    for ln in lines:
        if not ln:
            continue
        if title is None:
            if ln.startswith("# "):
                title = ln[2:].strip()
            continue
        if ln.startswith(("#", "-", "*", "|", ">", "```")):
            continue
        summary = ln
        break
    return title, summary


def group_of(mod):
    parts = mod.split(".")
    if len(parts) >= 3 and parts[1] == "Tests":
        return "Tests"
    if len(parts) >= 3:
        return parts[1]
    return "(root)"


def esc(s):
    return html.escape(s or "", quote=False)


HEADER = """<!DOCTYPE html>
<html lang="en">
<head>
  <meta charset="UTF-8">
  <meta name="viewport" content="width=device-width, initial-scale=1.0">
  <title>API Reference -- Morph</title>
  <meta name="description" content="Morph API reference: every Lean module of the specification, the compiler, and the runtime, with its purpose.">
  <link rel="stylesheet" href="../style.css">
  <link rel="icon" href="data:image/svg+xml,<svg xmlns='http://www.w3.org/2000/svg' viewBox='0 0 100 100'><text y='.9em' font-size='90'>M</text></svg>">
</head>
<body>
  <header>
    <nav>
      <a href="../index.html" class="logo">Morph</a>
      <div class="nav-links">
        <a href="../index.html#overview">Overview</a>
        <a href="../index.html#verification">Verification</a>
        <a href="specs.html">Specification</a>
        <a href="tools.html">Tools</a>
        <a href="index.html">Docs</a>
        <a href="../index.html#getting-started">Getting Started</a>
        <a href="https://github.com/WyattAu/morph" class="nav-cta">GitHub</a>
      </div>
    </nav>
  </header>

  <main>
    <section>
      <p style="margin-bottom:0.25rem"><a href="index.html">&larr; Documentation</a></p>
      <h1>API Reference</h1>
      <p class="tagline">Every Lean module of the specification, the compiler, and the runtime</p>
      <p class="description">Generated from the module documentation of the source tree by <code>scripts/gen-site-api.py</code>; the module page is its first doc block. Run <code>scripts/build-site.sh</code> to regenerate.</p>
    </section>
"""

FOOTER = """  </main>

  <footer>
    <p>Morph -- Formal Specification for an Agentic Programming Language</p>
    <p>
      <a href="https://github.com/WyattAu/morph">Source</a>
      <span class="sep">|</span>
      <a href="https://github.com/WyattAu/morph/blob/main/LICENSE">License (Apache-2.0)</a>
    </p>
  </footer>
</body>
</html>
"""


def main():
    ap = argparse.ArgumentParser()
    ap.add_argument("--out", default=str(DEFAULT_OUT))
    args = ap.parse_args()

    modules = {}
    for path in sorted((ROOT / "Morph").rglob("*.lean")):
        mod = module_of(path)
        title, summary = doc_of(path)
        modules[mod] = (title, summary, group_of(mod))

    groups = {}
    for mod, (title, summary, group) in modules.items():
        groups.setdefault(group, []).append((mod, title, summary))

    order = sorted(g for g in groups if g != "Tests")
    if "Tests" in groups:
        order.append("Tests")

    out = [HEADER]
    out.append("    <section>\n      <h2>Modules</h2>\n")
    out.append('      <p style="margin-bottom:1rem;font-size:0.9rem;color:var(--text-dim)">'
               f'{len(modules)} modules. Grouped by area; tests last.</p>\n')
    for group in order:
        label = "Core" if group == "(root)" else group
        out.append(f'      <h3>{esc(label)} <span style="color:var(--text-dim);'
                   f'font-weight:normal">({len(groups[group])})</span></h3>\n')
        out.append('      <ul class="doc-links">\n')
        for mod, title, summary in sorted(groups[group]):
            label = title or mod.rsplit(".", 1)[-1]
            line = f"        <li><code>{esc(mod)}</code> &mdash; {esc(label)}"
            if summary and summary != label:
                line += f": {esc(summary)}"
            out.append(line + "</li>\n")
        out.append("      </ul>\n")
    out.append("    </section>\n")
    out.append(FOOTER)

    out_path = Path(args.out)
    out_path.write_text("".join(out), encoding="utf-8")
    print(f"wrote {out_path} ({len(modules)} modules)")


if __name__ == "__main__":
    main()
