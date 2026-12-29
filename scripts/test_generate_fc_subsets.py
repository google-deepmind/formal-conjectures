#!/usr/bin/env python3
"""Exercise the subset generator without changing the checked-in benchmark sets."""

import json
from pathlib import Path
import shutil
import subprocess
import sys
import tempfile
import unittest


class SubsetEncodingTest(unittest.TestCase):
    def test_unicode_names_survive_generation(self):
        with tempfile.TemporaryDirectory() as tmp:
            root = Path(tmp)
            script = root / "scripts" / "generate_fc_subsets.py"
            script.parent.mkdir()
            shutil.copyfile(Path(__file__).with_name(script.name), script)
            output = root / "FormalConjectures" / "Subsets"
            output.mkdir(parents=True)
            problems = [
                {"module": "FormalConjectures.ErdosProblems.«36»",
                 "theorem": f"{kind}_α_{i}", "category": f"research {kind}"}
                for kind in ("open", "solved") for i in range(100)
            ]
            (root / "extracted_names.json").write_text(
                json.dumps({"problems": problems}, ensure_ascii=False), encoding="utf-8")

            # Catch implicit locale encodings even on machines that default to UTF-8.
            subprocess.run([sys.executable, "-X", "warn_default_encoding",
                            "-W", "error::EncodingWarning", str(script)],
                           check=True, stdout=subprocess.DEVNULL)
            for kind in ("Open", "Solved"):
                text = (output / f"FC100{kind}Set1.lean").read_text(encoding="utf-8")
                self.assertIn("import FormalConjectures.ErdosProblems.«36»", text)
                self.assertIn(f"decl_name% {kind.lower()}_α_0", text)
