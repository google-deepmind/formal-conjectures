#!/usr/bin/env python3
"""Exercise the subset generator without changing the checked-in benchmark sets."""

import json
from pathlib import Path
import shutil
import subprocess
import sys
import tempfile
import unittest

from generate_fc_subsets import generate_lean_file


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


class GenerateLeanFileTest(unittest.TestCase):

    def test_emits_module_header_and_linter_option(self):
        sample = [
            {
                "module": "FormalConjectures.ErdosProblems.«36»",
                "theorem": "Erdos36.erdos_36",
            },
            {
                "module": "FormalConjectures.Arxiv.«2501.03234».ArithmeticSumS",
                "theorem": "Arxiv.«2501.03234».conjecture_4_1",
            },
            {
                "module": "FormalConjectures.ErdosProblems.«36»",
                "theorem": "Erdos36.erdos_36.variants.lower",
            },
        ]
        output = generate_lean_file(sample, "FC100OpenSet1", "FC100OpenSet1\n\nDescription.")

        self.assertIn("-/\nmodule\n\n", output)
        self.assertIn("public import FormalConjecturesUtil.DeclName\n", output)
        self.assertIn("public import FormalConjecturesUtil\n", output)
        self.assertIn(
            "public import FormalConjectures.Arxiv.«2501.03234».ArithmeticSumS\n"
            "public import FormalConjectures.ErdosProblems.«36»\n",
            output,
        )
        self.assertEqual(
            output.count("public import FormalConjectures.ErdosProblems.«36»"),
            1,
        )
        self.assertIn("@[expose] public section\n", output)
        self.assertIn("set_option linter.style.imports false\n", output)
        self.assertIn(
            "def problems : List Name := [\n"
            "  decl_name% Erdos36.erdos_36,\n"
            "  decl_name% Arxiv.«2501.03234».conjecture_4_1,\n"
            "  decl_name% Erdos36.erdos_36.variants.lower\n"
            "]\n",
            output,
        )


if __name__ == "__main__":
    unittest.main()
