#!/usr/bin/env python3
"""Check every internal link of the static site (workshop item T5).

Scans `site/**/*.html` for `href`/`src` attributes, resolves each relative
target against the page's directory, and reports the ones that name no
existing file. External URLs, anchors, and data: URIs are skipped.

Exit code 0 when every internal link resolves.
"""

import re
import sys
from pathlib import Path

ROOT = Path(__file__).resolve().parent.parent
SITE = ROOT / "site"

ATTR_RE = re.compile(r'(?:href|src)="([^"]+)"')


def main():
    pages = sorted(SITE.rglob("*.html"))
    bad = 0
    checked = 0
    for page in pages:
        text = page.read_text(encoding="utf-8", errors="replace")
        for target in ATTR_RE.findall(text):
            if target.startswith(("http://", "https://", "mailto:", "data:", "#")):
                continue
            path = target.split("#", 1)[0]
            if not path:
                continue
            checked += 1
            resolved = (page.parent / path).resolve()
            if not resolved.exists():
                bad += 1
                print(f"BROKEN {page.relative_to(ROOT)} -> {target}")
    if bad:
        print(f"{bad} broken link(s) out of {checked}")
        return 1
    print(f"{checked} internal links resolve across {len(pages)} pages")
    return 0


if __name__ == "__main__":
    sys.exit(main())
