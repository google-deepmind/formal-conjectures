#!/usr/bin/env python3
# Copyright 2026 The Formal Conjectures Authors.
# SPDX-License-Identifier: Apache-2.0
"""Lean 4.34.1 / Mathlib v4.34.1 compatibility patches for the pinned AEGIS #606 sources.

Usage: aegis_lean434_compat.py <aegis-lean-dir>

Each patch replaces one exact text that must occur exactly once. The patches only
follow Mathlib renames and statement changes. They add no axioms and no sorry.
"""
from pathlib import Path
import sys

PATCHES = {
    "WeilXiLogDerivDecompositionV10.lean": [
        # Mathlib v4.34.1 states `logDeriv_mul` for `f * g`, not for a lambda.
        ("""  change
    _root_.logDeriv (fun z : ℂ =>
      (Real.pi : ℂ) ^ (-z / 2) * Complex.Gamma (z / 2)) s =
      _
  rw [_root_.logDeriv_mul""",
         """  change _root_.logDeriv (p * g) s = _
  rw [_root_.logDeriv_mul"""),
    ],
}

def main() -> None:
    root = Path(sys.argv[1])
    for name, patches in PATCHES.items():
        path = root / name
        text = path.read_text(encoding="utf-8")
        for old, new in patches:
            count = text.count(old)
            if count != 1:
                raise SystemExit(f"{name}: expected one occurrence, found {count}")
            text = text.replace(old, new, 1)
        path.write_text(text, encoding="utf-8")
        print(f"LEAN434_COMPAT {name} patches={len(patches)}")

if __name__ == "__main__":
    main()
