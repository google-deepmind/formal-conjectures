#!/usr/bin/env python3
# Copyright 2026 The Formal Conjectures Authors.
#
# Licensed under the Apache License, Version 2.0 (the "License");
# you may not use this file except in compliance with the License.
# You may obtain a copy of the License at
#
#     https://www.apache.org/licenses/LICENSE-2.0
#
# Unless required by applicable law or agreed to in writing, software
# distributed under the License is distributed on an "AS IS" BASIS,
# WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied.
# See the License for the specific language governing permissions and
# limitations under the License.
"""Tests for `check_metadata_integrity.py`.

Run with `python3 -m unittest discover -s scripts -p 'test_*.py'`.
No dependencies beyond the standard library.
"""

import contextlib
import io
import json
import os
import pathlib
import tempfile
import unittest
import unittest.mock

import check_metadata_integrity as cmi


def problem(
    theorem="thm",
    module="FormalConjectures.ErdosProblems.«36»",
    category="research open",
    subjects=None,
    formal_proofs=None,
    has_proof=False,
):
    return {
        "theorem": theorem,
        "module": module,
        "category": category,
        "subjects": ["11"] if subjects is None else subjects,
        "formalProofs": [] if formal_proofs is None else formal_proofs,
        "hasSorryFreeProof": has_proof,
    }


def make_repo(root, lean_files=(), site_collections=()):
    for rel in lean_files:
        path = root / rel
        path.parent.mkdir(parents=True, exist_ok=True)
        path.write_text("-- stub\n", encoding="utf-8")
    if site_collections:
        build_js = root / "site" / "build.js"
        build_js.parent.mkdir(parents=True, exist_ok=True)
        entries = "\n".join(
            f"  {name}: {{ name: '{name}', url: null }},"
            for name in site_collections
        )
        build_js.write_text(
            f"const SOURCE_COLLECTIONS = {{\n{entries}\n}};\n",
            encoding="utf-8",
        )


class ValidateProblemsTest(unittest.TestCase):

    def test_valid_entries_including_guillemet_dots(self):
        with tempfile.TemporaryDirectory() as tmp:
            root = pathlib.Path(tmp)
            make_repo(
                root,
                lean_files=["FormalConjectures/Arxiv/1609.08688.lean"],
                site_collections=["Arxiv"],
            )
            blocking, unlisted = cmi.validate_problems([
                problem(
                    theorem="Arxiv.«1609.08688».main",
                    module="FormalConjectures.Arxiv.«1609.08688»",
                    formal_proofs=[{
                        "link": "https://palomar-registry.org/entry.html?id=PALOMAR-2026-11-29-000115",
                        "kind": "lean4",
                        "conditions": [],
                    }],
                ),
            ], "test", repo_root=root)
            self.assertEqual(blocking, [])
            self.assertEqual(unlisted, {})

    def test_exact_duplicate_detected(self):
        p = problem()
        blocking, _ = cmi.validate_problems([p, p], "test")
        self.assertEqual([b[0] for b in blocking], ["duplicate_theorem"])

    def test_display_id_collision_detected(self):
        blocking, _ = cmi.validate_problems([
            problem(theorem="«foo».bar", module="FormalConjectures.Other.A"),
            problem(theorem="foo.bar", module="FormalConjectures.Other.A"),
        ], "test")
        self.assertEqual([b[0] for b in blocking], ["duplicate_display_id"])

    def test_invalid_module_prefix_detected(self):
        blocking, _ = cmi.validate_problems([
            problem(module="OtherRoot.Sub"),
        ], "test")
        self.assertEqual([b[0] for b in blocking], ["invalid_module_prefix"])

    def test_missing_collection_dir_and_file_detected(self):
        with tempfile.TemporaryDirectory() as tmp:
            root = pathlib.Path(tmp)
            make_repo(root, lean_files=[], site_collections=["ErdosProblems"])
            blocking, _ = cmi.validate_problems([problem()], "test", repo_root=root)
            codes = {b[0] for b in blocking}
            self.assertEqual(codes, {"missing_collection_dir", "missing_source_file"})

    def test_missing_source_file_inside_existing_collection(self):
        with tempfile.TemporaryDirectory() as tmp:
            root = pathlib.Path(tmp)
            make_repo(
                root,
                lean_files=["FormalConjectures/ErdosProblems/1.lean"],
                site_collections=["ErdosProblems"],
            )
            blocking, _ = cmi.validate_problems([
                problem(module="FormalConjectures.ErdosProblems.«999»"),
            ], "test", repo_root=root)
            self.assertEqual([b[0] for b in blocking], ["missing_source_file"])

    def test_unlisted_site_collection_is_advisory_only(self):
        with tempfile.TemporaryDirectory() as tmp:
            root = pathlib.Path(tmp)
            make_repo(
                root,
                lean_files=["FormalConjectures/LittProblems/P1.lean"],
                site_collections=["ErdosProblems"],
            )
            blocking, unlisted = cmi.validate_problems([
                problem(module="FormalConjectures.LittProblems.P1"),
            ], "test", repo_root=root)
            self.assertEqual(blocking, [])
            self.assertEqual(unlisted, {"LittProblems": 1})

    def test_invalid_formal_proofs_detected(self):
        blocking, _ = cmi.validate_problems([
            problem(formal_proofs=[
                "https://example.com/not-a-dict",
                {"kind": "", "link": "https://example.com/ok"},
                {"kind": "lean4", "link": "ftp://example.com/bad-scheme"},
                {"kind": "lean4", "link": "https://example.com/has space"},
                {"kind": "lean4", "link": "https:///no-host"},
            ]),
        ], "test")
        self.assertEqual(len(blocking), 5)
        self.assertEqual({b[0] for b in blocking}, {"invalid_formal_proof"})

    def test_missing_or_empty_required_fields_raise_data_error(self):
        for field in ("theorem", "module", "category", "subjects", "formalProofs", "hasSorryFreeProof"):
            entry = problem()
            del entry[field]
            with self.assertRaisesRegex(cmi.DataError, field):
                cmi.validate_problems([entry], "test")
        blank = problem(theorem="   ")
        with self.assertRaisesRegex(cmi.DataError, "theorem"):
            cmi.validate_problems([blank], "test")


class MainTest(unittest.TestCase):

    def setUp(self):
        self.dir = pathlib.Path(self.enterContext(tempfile.TemporaryDirectory()))
        self.summary = self.dir / "summary.md"
        self.enterContext(unittest.mock.patch.dict(
            os.environ, {"GITHUB_STEP_SUMMARY": str(self.summary)}))

    def write_extraction(self, problems):
        path = self.dir / "conjectures.json"
        path.write_text(json.dumps({"problems": problems}), encoding="utf-8")
        return str(path)

    def run_main(self, argv):
        out = io.StringIO()
        with contextlib.redirect_stdout(out):
            code = cmi.main(argv)
        summary = self.summary.read_text(encoding="utf-8") if self.summary.exists() else ""
        return code, out.getvalue(), summary

    def test_advisory_unlisted_collection_exits_zero(self):
        repo = self.dir / "repo"
        make_repo(
            repo,
            lean_files=["FormalConjectures/Randomstrasse/R1.lean"],
            site_collections=["ErdosProblems"],
        )
        path = self.write_extraction([
            problem(module="FormalConjectures.Randomstrasse.R1"),
        ])
        code, out, summary = self.run_main(["--repo-root", str(repo), path])
        self.assertEqual(code, 0)
        self.assertNotIn("::error", out)
        self.assertIn("`Randomstrasse` (1 problem(s))", summary)

    def test_blocking_failure_exits_one_and_annotates(self):
        repo = self.dir / "repo"
        make_repo(
            repo,
            lean_files=["FormalConjectures/ErdosProblems/1.lean"],
            site_collections=["ErdosProblems"],
        )
        path = self.write_extraction([
            problem(
                module="FormalConjectures.ErdosProblems.«1»",
                formal_proofs=[{"kind": "lean4", "link": "not-a-url"}],
            ),
        ])
        code, out, summary = self.run_main(["--repo-root", str(repo), path])
        self.assertEqual(code, 1)
        self.assertIn("::error file=FormalConjectures/ErdosProblems/1.lean,title=invalid_formal_proof::", out)
        self.assertIn("**Failing**", summary)

    def test_malformed_json_exits_two(self):
        path = self.dir / "bad.json"
        path.write_text("{not json", encoding="utf-8")
        code, out, _ = self.run_main([str(path)])
        self.assertEqual(code, 2)
        self.assertIn("::error::", out)


if __name__ == "__main__":
    unittest.main()
