"""Regression checks for the temporary Verso duplicate-docstring workaround.

The pinned exporter repeats docstrings for `to_additive` declarations, causing
HTML rendering to fail with duplicate search IDs. Remove these tests together
with `deduplicate_literate_docstrings.py` and its workflow step once the pinned
Verso version renders these declarations correctly without the workaround.
"""

from copy import deepcopy
from pathlib import Path
import subprocess
import sys
import tempfile
import unittest

from deduplicate_literate_docstrings import deduplicate


class DeduplicateDocstringsTest(unittest.TestCase):
    def test_to_additive_repetition_preserves_code_and_distinct_docs(self):
        doc = {"markdown": [0, "Finset.IsDifferenceBasis", {"blocks": [{"p": "Difference basis"}]}]}
        other = {"markdown": [0, "Finset.IsRatioBasis", {"blocks": [{"p": "Ratio basis"}]}]}
        module = {"markdownModDoc": {"blocks": []}}
        unnamed = {"markdown": [0, None, {"blocks": []}]}
        code = {"highlighted": 42}
        page = {"items": {"items": [{"code": [module, doc, code, deepcopy(doc), other, unnamed]}]}}
        self.assertEqual(deduplicate(page), 1)
        self.assertEqual(page["items"]["items"][0]["code"], [module, doc, code, other, unnamed])
        self.assertEqual(deduplicate(page), 0)

    def test_conflicting_named_docs_are_reported(self):
        page = {"items": {"items": [{"code": [
            {"markdown": [0, "f", {"blocks": ["first"]}]},
            {"markdown": [0, "f", {"blocks": ["second"]}]},
        ]}]}}
        with self.assertRaisesRegex(ValueError, "Conflicting docstrings for f"):
            deduplicate(page)

    def test_cli_preserves_unique_pages_and_auxiliary_json(self):
        with tempfile.TemporaryDirectory() as directory:
            root = Path(directory)
            unique = '{"module":"Example","items":{"items":[]}}\n'
            (root / "Example.json").write_text(unique)
            auxiliary = '{"images": []}\n'
            (root / "images.json").write_text(auxiliary)
            subprocess.run([sys.executable, str(Path(__file__).with_name(
                "deduplicate_literate_docstrings.py")), directory], check=True, capture_output=True)
            self.assertEqual((root / "Example.json").read_text(), unique)
            self.assertEqual((root / "images.json").read_text(), auxiliary)


if __name__ == "__main__":
    unittest.main()
