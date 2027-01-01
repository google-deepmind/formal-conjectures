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

"""Unit tests for scripts/lake-build-wrapper.py."""

import importlib
import io
import json
import os
import tempfile
import unittest
from unittest.mock import patch

wrapper = importlib.import_module("lake-build-wrapper")


class BuildOutputProcessorTest(unittest.TestCase):

    def setUp(self):
        self.processor = wrapper.BuildOutputProcessor()

    def test_normal_lines_grouping(self):
        output = io.StringIO()
        with patch("sys.stdout", output):
            self.processor.process_line("✔ [1/10] Built Module1\n")
            self.processor.process_line("✔ [2/10] Built Module2\n")
            self.processor.finalize()

        captured = output.getvalue()
        self.assertIn("::group::Build progress [starting at 1/10]", captured)
        self.assertIn("::endgroup::", captured)
        summary = self.processor.get_summary()
        self.assertEqual(summary["error_count"], 0)
        self.assertEqual(summary["warning_count"], 0)

    def test_error_line_detection_and_summary(self):
        output = io.StringIO()
        with patch("sys.stdout", output):
            self.processor.process_line("✔ [1/2] Built Module1\n")
            self.processor.process_line("✖ [2/2] Building Module2\n")
            self.processor.process_line("error: Module2.lean:10:5: unknown identifier\n")
            self.processor.process_line("error: build failed\n")
            self.processor.finalize()

        captured = output.getvalue()
        self.assertIn("::group::\x1b[31m✖ [2/2] Building Module2\x1b[0m", captured)
        summary = self.processor.get_summary()
        self.assertEqual(summary["error_count"], 1)
        self.assertEqual(len(summary["errors"]), 1)
        self.assertIn("error: Module2.lean:10:5: unknown identifier", summary["errors"][0]["messages"])

    def test_warning_line_detection_and_summary(self):
        output = io.StringIO()
        with patch("sys.stdout", output):
            self.processor.process_line("⚠ [1/1] Built Module1\n")
            self.processor.process_line("warning: Module1.lean:5:0: unused variable\n")
            self.processor.process_line("Build completed successfully (1 job).\n")
            self.processor.finalize()

        summary = self.processor.get_summary()
        self.assertEqual(summary["warning_count"], 1)
        self.assertEqual(len(summary["warnings"]), 1)
        self.assertIn("warning: Module1.lean:5:0: unused variable", summary["warnings"][0]["messages"])

    def test_guillemet_module_file_info(self):
        output = io.StringIO()
        with patch("sys.stdout", output):
            self.processor.process_line(
                "⚠ [1/3] Built FormalConjectures.ErdosProblems.«361»\n"
            )
            self.processor.process_line("warning: dummy\n")
            self.processor.process_line(
                "✖ [2/3] Building FormalConjectures.Arxiv.«2309.09788».VanDamHaemersConjecture\n"
            )
            self.processor.process_line("error: dummy\n")
            self.processor.process_line("ℹ [3/3] Building batteries:extraDep\n")
            self.processor.process_line("info: dummy\n")
            self.processor.finalize()

        summary = self.processor.get_summary()
        self.assertEqual(
            summary["warnings"][0]["file_info"]["file"],
            "FormalConjectures/ErdosProblems/361.lean",
        )
        self.assertEqual(
            summary["errors"][0]["file_info"]["file"],
            "FormalConjectures/Arxiv/2309.09788/VanDamHaemersConjecture.lean",
        )
        self.assertIsNone(summary["infos"][0]["file_info"]["file"])

    def test_guillemet_colon_and_spaces(self):
        self.assertEqual(
            self.processor.extract_file_info(
                "✔ [1/3] Built FormalConjectures.Erdos.«a:b»"
            ),
            {
                "current": 1,
                "total": 3,
                "target": "FormalConjectures.Erdos.«a:b»",
                "file": "FormalConjectures/Erdos/a:b.lean",
            },
        )
        self.assertEqual(
            self.processor.extract_file_info(
                "✔ [2/3] Built FormalConjectures.Erdos.«foo bar» (1.2s)"
            ),
            {
                "current": 2,
                "total": 3,
                "target": "FormalConjectures.Erdos.«foo bar»",
                "file": "FormalConjectures/Erdos/foo bar.lean",
            },
        )
        self.assertEqual(
            self.processor.extract_file_info(
                "ℹ [3/3] Building FormalConjectures.Erdos.«foo bar»:o"
            ),
            {
                "current": 3,
                "total": 3,
                "target": "FormalConjectures.Erdos.«foo bar»:o",
                "file": None,
            },
        )


if __name__ == "__main__":
    unittest.main()
