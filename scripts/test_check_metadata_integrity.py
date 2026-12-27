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
"""Tests for `scripts/check_metadata_integrity.py`.

Run with `python3 -m unittest discover -s scripts -p 'test_*.py'`.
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
            blocking, unlisted, warnings = cmi.validate_problems([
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
            self.assertEqual(warnings, [])

    def test_omitted_formal_proofs_allowed_and_non_list_rejected(self):
        entry = problem()
        del entry["formalProofs"]
        blocking, unlisted, warnings = cmi.validate_problems([entry], "test")
        self.assertEqual(blocking, [])
        self.assertEqual(unlisted, {})
        self.assertEqual(warnings, [])

        for bad_value in (None, {}, "lean4", 123):
            bad = problem()
            bad["formalProofs"] = bad_value
            with self.assertRaisesRegex(cmi.DataError, "formalProofs.*not a list"):
                cmi.validate_problems([bad], "test")

    def test_exact_duplicate_detected(self):
        p = problem()
        blocking, _, _ = cmi.validate_problems([p, p], "test")
        self.assertEqual([b[0] for b in blocking], ["duplicate_theorem"])

    def test_display_id_collision_detected(self):
        blocking, _, _ = cmi.validate_problems([
            problem(theorem="«foo».bar", module="FormalConjectures.Other.A"),
            problem(theorem="foo.bar", module="FormalConjectures.Other.A"),
        ], "test")
        self.assertEqual([b[0] for b in blocking], ["duplicate_display_id"])

    def test_invalid_module_prefix_detected(self):
        blocking, _, _ = cmi.validate_problems([
            problem(module="OtherRoot.Sub"),
        ], "test")
        self.assertEqual([b[0] for b in blocking], ["invalid_module_prefix"])

    def test_malformed_and_traversal_modules_rejected(self):
        with tempfile.TemporaryDirectory() as tmp:
            base = pathlib.Path(tmp)
            repo = base / "repo"
            make_repo(repo, lean_files=["FormalConjectures/A/Ok.lean"], site_collections=["A"])
            # Place a target outside FormalConjectures/ that traversal would hit.
            secret = base / "secret.lean"
            secret.write_text("-- outside repo\n", encoding="utf-8")

            cases = [
                "FormalConjectures.A.«../../../secret»",
                "FormalConjectures..Foo",
                "FormalConjectures.A.",
                "FormalConjectures.A.«Foo",
                "FormalConjectures.A.Foo»",
                "FormalConjectures.A.«..».B",
                "FormalConjectures.A.«foo/bar»",
                "FormalConjectures.A.«foo\\bar»",
            ]
            for mod in cases:
                blocking, unlisted, warnings = cmi.validate_problems(
                    [problem(module=mod)], "test", repo_root=repo
                )
                self.assertEqual(
                    [b[0] for b in blocking],
                    ["invalid_module_prefix"],
                    f"unexpected result for module {mod!r}: {blocking}",
                )
                self.assertEqual(unlisted, {})
                self.assertEqual(warnings, [])

    def test_symlink_escape_rejected(self):
        with tempfile.TemporaryDirectory() as tmp:
            base = pathlib.Path(tmp)
            repo = base / "repo"
            make_repo(repo, lean_files=["FormalConjectures/A/Ok.lean"], site_collections=["A"])
            outside = base / "outside.lean"
            outside.write_text("-- outside\n", encoding="utf-8")
            link = repo / "FormalConjectures" / "A" / "Esc.lean"
            link.symlink_to(outside)
            blocking, _, _ = cmi.validate_problems(
                [problem(module="FormalConjectures.A.Esc")], "test", repo_root=repo
            )
            self.assertEqual([b[0] for b in blocking], ["invalid_module_prefix"])

    def test_missing_collection_dir_and_file_detected_without_advisory(self):
        with tempfile.TemporaryDirectory() as tmp:
            root = pathlib.Path(tmp)
            make_repo(root, lean_files=[], site_collections=["Other"])
            blocking, unlisted, _ = cmi.validate_problems([problem()], "test", repo_root=root)
            codes = {b[0] for b in blocking}
            self.assertEqual(codes, {"missing_collection_dir", "missing_source_file"})
            self.assertEqual(unlisted, {})

    def test_missing_source_file_inside_existing_collection(self):
        with tempfile.TemporaryDirectory() as tmp:
            root = pathlib.Path(tmp)
            make_repo(
                root,
                lean_files=["FormalConjectures/ErdosProblems/1.lean"],
                site_collections=["ErdosProblems"],
            )
            blocking, _, _ = cmi.validate_problems([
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
            blocking, unlisted, warnings = cmi.validate_problems([
                problem(module="FormalConjectures.LittProblems.P1"),
            ], "test", repo_root=root)
            self.assertEqual(blocking, [])
            self.assertEqual(unlisted, {"LittProblems": 1})
            self.assertEqual(warnings, [])

    BROWSER_INVALID_HOST_URLS = (
        "https://%zz.example/proof",
        "https://%20.example/proof",
        "https://ex%2Fample.com/proof",
        "https://ex%25ample.com/proof",
        "https://ex%ffample.com/proof",
        "https://[::1%25eth0]/x",
        "https://999.999.999.999/x",
        "https://1.2.3.4.5/x",
        "https://xn--invalid---/x",
        "https://ex<ample.com/x",
    )

    def test_valid_and_invalid_http_urls(self):
        valid_urls = [
            "https://example.com",
            "HTTPS://example.com/upper",
            "http://example.com:8080/path?a=1&b=2#frag",
            "https://example.com:65535/max-port",
            "https://example.com:/empty-port",
            "https://example.com:0080/leading-zero-port",
            "https://palomar-registry.org/entry.html?id=PALOMAR-2026-11-29-000115",
            "https://github.com/google-deepmind/formal-conjectures",
            "https://bücher.example/Straße",
            "https://%C3%BC.example/x",
            "https://xn--bcher-kva.example/x",
            "https://[::1]/x",
            "https://[2001:db8::1]:8443/x",
            "https://127.0.0.1/x",
            "https://example.com./x",
            "https://ex%2dample.com/x",
            "https://ex%2Eample.com/x",
            "https://example.com/path%zz",
        ]
        for url in valid_urls:
            self.assertTrue(cmi.is_valid_http_url(url), url)

        invalid_urls = [
            "",
            None,
            123,
            "ftp://example.com/bad-scheme",
            "https://example.com/has space",
            "https:///no-host",
            "https://:80/x",
            "https://user:pass@/x",
            "https://example.com:abc/x",
            "https://example.com:999999/x",
            "https://example.com:65536/x",
            "https://example.com:0/x",
            "https://./x",
            "https://../x",
            "https://example.com\\@evil.com",
            "https://example.com/a\x00b",
            "https://example.com/a\x07b",
            "https://example.com/a\x1fb",
            "https://example.com/a\x7fb",
            *self.BROWSER_INVALID_HOST_URLS,
            "https://%2e%2e.example/x",
            "https://ex%00.example/x",
            "https://example.com%3a80/x",
            "https://xn--.example/x",
            "https://127.1/x",
            "https://a..b.example/x",
            "https://example.com:80:90/x",
            "https://[::1]extra/x",
        ]
        for url in invalid_urls:
            self.assertFalse(cmi.is_valid_http_url(url), repr(url))

    def test_browser_unparseable_host_rejected_in_formal_proofs(self):
        blocking, _, _ = cmi.validate_problems([
            problem(formal_proofs=[
                {"kind": "lean4", "link": u} for u in self.BROWSER_INVALID_HOST_URLS
            ]),
        ], "test")
        self.assertEqual(len(blocking), len(self.BROWSER_INVALID_HOST_URLS))
        self.assertEqual({b[0] for b in blocking}, {"invalid_formal_proof"})
        for url, finding in zip(self.BROWSER_INVALID_HOST_URLS, blocking):
            self.assertIn(url, finding[3])

    def test_invalid_formal_proofs_detected(self):
        blocking, _, _ = cmi.validate_problems([
            problem(formal_proofs=[
                "https://example.com/not-a-dict",
                {"kind": "", "link": "https://example.com/ok"},
                {"kind": "lean4\n::error::x", "link": "https://example.com/ok"},
                {"kind": "unknown_kind", "link": "https://example.com/ok"},
                {"kind": "lean4", "link": "ftp://example.com/bad-scheme"},
                {"kind": "lean4", "link": "https://example.com/has space"},
                {"kind": "lean4", "link": "https:///no-host"},
                {"kind": "lean4", "link": "https://example.com/ok", "conditions": "not-a-list"},
                {"kind": "lean4", "link": "https://example.com/ok", "conditions": [123]},
                {"kind": "lean4", "link": "https://example.com/ok", "conditions": ["  "]},
                {"kind": "lean4", "link": "https://example.com/ok", "conditions": ["a\nb"]},
            ]),
        ], "test")
        self.assertEqual(len(blocking), 11)
        self.assertEqual({b[0] for b in blocking}, {"invalid_formal_proof"})

    def test_valid_formal_proof_kinds_and_conditions(self):
        blocking, _, _ = cmi.validate_problems([
            problem(formal_proofs=[
                {"kind": "formal_conjectures", "link": "https://example.com/1", "conditions": []},
                {"kind": "lean4", "link": "https://example.com/2", "conditions": ["RH"]},
                {"kind": "other_system", "link": "https://example.com/3"},
            ]),
        ], "test")
        self.assertEqual(blocking, [])

    def test_missing_or_invalid_required_fields_raise_data_error(self):
        for field in ("theorem", "module", "category", "subjects", "hasSorryFreeProof"):
            entry = problem()
            del entry[field]
            with self.assertRaisesRegex(cmi.DataError, field):
                cmi.validate_problems([entry], "test")
        blank = problem(theorem="   ")
        with self.assertRaisesRegex(cmi.DataError, "theorem"):
            cmi.validate_problems([blank], "test")
        ctrl = problem(theorem="thm\x00x")
        with self.assertRaisesRegex(cmi.DataError, "control characters"):
            cmi.validate_problems([ctrl], "test")
        bad_subjects = problem(subjects=["11", 123])
        with self.assertRaisesRegex(cmi.DataError, "subjects\\[1\\]"):
            cmi.validate_problems([bad_subjects], "test")
        bad_subj_list = problem(subjects="11")
        with self.assertRaisesRegex(cmi.DataError, "not a list"):
            cmi.validate_problems([bad_subj_list], "test")
        bad_bool = problem(has_proof=1)
        with self.assertRaisesRegex(cmi.DataError, "not a bool"):
            cmi.validate_problems([bad_bool], "test")

    def test_nonexistent_or_file_repo_root_raises_data_error(self):
        with tempfile.TemporaryDirectory() as tmp:
            base = pathlib.Path(tmp)
            missing = base / "missing"
            with self.assertRaisesRegex(cmi.DataError, "not a directory"):
                cmi.validate_problems([problem()], "test", repo_root=missing)
            a_file = base / "file.txt"
            a_file.write_text("x", encoding="utf-8")
            with self.assertRaisesRegex(cmi.DataError, "not a directory"):
                cmi.validate_problems([problem()], "test", repo_root=a_file)


class ParseSiteCollectionsTest(unittest.TestCase):

    def _parse(self, content):
        with tempfile.TemporaryDirectory() as tmp:
            path = pathlib.Path(tmp) / "build.js"
            path.write_text(content, encoding="utf-8")
            return cmi.parse_site_collections(path)

    def test_nested_multiline_objects_do_not_spoof_keys(self):
        js = (
            "const SOURCE_COLLECTIONS = {\n"
            "  ErdosProblems: {\n"
            "    name: 'Erdős Problems',\n"
            "    url: 'https://www.erdosproblems.com/',\n"
            "  },\n"
            "  // FakeCol: { name: 'Fake', url: null },\n"
            "  /* BlockFake: { name: 'Block', url: null }, */\n"
            "  \"QuotedCol\": { name: 'Quoted', url: null },\n"
            "};\n"
        )
        self.assertEqual(self._parse(js), {"ErdosProblems", "QuotedCol"})

    def test_single_line_no_semicolon_and_indented_brace(self):
        self.assertEqual(
            self._parse(
                "const SOURCE_COLLECTIONS = { A: { name: 'A', url: 'https://a.example' }, B: { url: null } };"
            ),
            {"A", "B"},
        )
        self.assertEqual(
            self._parse(
                "  const SOURCE_COLLECTIONS = {\n"
                "    ErdosProblems: { name: 'Erdos', url: 'https://x.test' }\n"
                "  }\n"
            ),
            {"ErdosProblems"},
        )

    def test_empty_and_unclosed_raise_data_error(self):
        with self.assertRaisesRegex(cmi.DataError, "no keys"):
            self._parse("const SOURCE_COLLECTIONS = {\n};\n")
        with self.assertRaisesRegex(cmi.DataError, "unclosed"):
            self._parse("const SOURCE_COLLECTIONS = { A: { name: 'A' };\n")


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

    def test_annotation_injection_is_escaped(self):
        out = io.StringIO()
        with contextlib.redirect_stdout(out):
            cmi.annotate(
                "error",
                "bad:code,1",
                "FormalConjectures.A.«x,y:z%1»",
                "line1\n::warning::injected\rline2%done",
            )
        rendered = out.getvalue()
        self.assertEqual(len(rendered.splitlines()), 1)
        self.assertIn("file=FormalConjectures/A/x%2Cy%3Az%251.lean", rendered)
        self.assertIn("title=bad%3Acode%2C1", rendered)
        self.assertIn("line1%0A::warning::injected%0Dline2%25done", rendered)

    def test_malformed_json_and_nan_exit_two(self):
        path = self.dir / "bad.json"
        path.write_text("{not json", encoding="utf-8")
        code, out, _ = self.run_main([str(path)])
        self.assertEqual(code, 2)
        self.assertIn("::error::", out)

        nan_path = self.dir / "nan.json"
        nan_path.write_text('{"problems": [], "extra": NaN}', encoding="utf-8")
        code, out, _ = self.run_main([str(nan_path)])
        self.assertEqual(code, 2)
        self.assertIn("NaN", out)

    def test_missing_repo_root_exits_two(self):
        path = self.write_extraction([problem()])
        code, out, _ = self.run_main(["--repo-root", str(self.dir / "nope"), path])
        self.assertEqual(code, 2)
        self.assertIn("not a directory", out)

    def test_unparseable_source_collections_is_advisory_warning(self):
        repo = self.dir / "repo_frozen"
        make_repo(repo, lean_files=["FormalConjectures/ErdosProblems/36.lean"])
        build_js = repo / "site" / "build.js"
        build_js.parent.mkdir(parents=True, exist_ok=True)
        build_js.write_text(
            "const SOURCE_COLLECTIONS = Object.freeze({\n"
            "  ErdosProblems: { name: 'Erdős Problems', url: null },\n"
            "});\n",
            encoding="utf-8",
        )
        valid_path = self.write_extraction([problem()])
        code, out, summary = self.run_main(["--repo-root", str(repo), valid_path])
        self.assertEqual(code, 0)
        self.assertIn("::warning file=site/build.js,title=site_collections_unavailable::", out)
        self.assertNotIn("::error", out)
        self.assertIn("unlisted_site_collection: skipped", out)
        self.assertIn("| `unlisted_site_collection` | advisory | skipped |", summary)
        self.assertIn("Warnings:", summary)

        # Blocking checks must still run and exit 1 (not 2) when build.js fails to parse.
        self.summary.unlink()
        bad_path = self.write_extraction([
            problem(formal_proofs=[{"kind": "lean4", "link": "https://%zz.example/proof"}]),
        ])
        code, out, summary = self.run_main(["--repo-root", str(repo), bad_path])
        self.assertEqual(code, 1)
        self.assertIn("::warning file=site/build.js,title=site_collections_unavailable::", out)
        self.assertIn("::error file=FormalConjectures/ErdosProblems/36.lean,title=invalid_formal_proof::", out)
        self.assertIn("unlisted_site_collection: skipped", out)
        self.assertIn("**Failing**", summary)

    def test_corrupt_build_js_is_advisory_warning(self):
        repo = self.dir / "repo_corrupt"
        make_repo(repo, lean_files=["FormalConjectures/ErdosProblems/36.lean"])
        build_js = repo / "site" / "build.js"
        build_js.parent.mkdir(parents=True, exist_ok=True)
        build_js.write_bytes(b"\xff\xfe\x00")
        valid_path = self.write_extraction([problem()])
        code, out, _ = self.run_main(["--repo-root", str(repo), valid_path])
        self.assertEqual(code, 0)
        self.assertIn("::warning file=site/build.js,title=site_collections_unavailable::", out)
        self.assertNotIn("::error", out)
        self.assertIn("unlisted_site_collection: skipped", out)


if __name__ == "__main__":
    unittest.main()
