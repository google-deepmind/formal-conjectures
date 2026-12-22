#!/usr/bin/env python3
"""Remove repeated declaration docstrings emitted by the pinned Verso exporter.

This is a temporary workaround for duplicate docstrings from `to_additive`
declarations, which cause HTML rendering to fail with duplicate search IDs.
Remove this script, its regression tests, and its workflow step once the pinned
Verso version renders these declarations correctly without the workaround.
"""

import argparse
import json
from pathlib import Path


def deduplicate(page: dict) -> int:
    """Keep one copy of each identical named docstring, preserving code and module docs."""
    seen = {}
    removed = 0
    for item in page["items"]["items"]:
        code = []
        for fragment in item["code"]:
            kind = next((key for key in ("markdown", "verso") if key in fragment), None)
            if kind is not None:
                indent, name, doc = fragment[kind]
                if name is not None:
                    previous = seen.get(name)
                    if previous is not None:
                        if previous != (kind, doc):
                            raise ValueError(f"Conflicting docstrings for {name}")
                        removed += 1
                        continue
                    seen[name] = (kind, doc)
            code.append(fragment)
        item["code"] = code
    return removed


def main() -> None:
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("literate_root", type=Path)
    args = parser.parse_args()
    removed = 0
    for path in sorted(args.literate_root.rglob("*.json")):
        page = json.loads(path.read_text())
        if not isinstance(page, dict) or "module" not in page or "items" not in page:
            continue
        count = deduplicate(page)
        if count:
            path.write_text(json.dumps(page, ensure_ascii=False, separators=(",", ":")))
            print(f"Removed {count} duplicate docstring(s): {path}")
            removed += count
    print(f"Removed {removed} duplicate docstring(s).")


if __name__ == "__main__":
    main()
