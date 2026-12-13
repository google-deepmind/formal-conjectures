# Copyright 2026 The Formal Conjectures Authors.
# SPDX-License-Identifier: Apache-2.0
"""Regression cases for source selection in the PR606 and proved-window workflows."""
from pathlib import Path
import tempfile
import unittest

from rh_pr63_sources import check_shared_modules, source_for


class SourceProject(unittest.TestCase):
    def setUp(self):
        tmp = tempfile.TemporaryDirectory()
        self.addCleanup(tmp.cleanup)
        self.project = Path(tmp.name)
        # The workflow installs elan without a default. Subprocesses with cwd
        # outside the checkout need the same explicit toolchain as the project.
        pin = Path(__file__).resolve().parents[1] / "lean-toolchain"
        (self.project / "lean-toolchain").write_bytes(pin.read_bytes())
        self.compat = self.project / "Compat"
        self.raw = self.project / "Raw"
        self.roots = [self.compat, self.raw]
        self.compat.mkdir()
        self.raw.mkdir()


class SourceSelection(SourceProject):
    def test_checked_in_shadow(self):
        port = Path(__file__).resolve().parents[1] / "AegisRH/PR606"
        name = "RestrictedWeilCriterionTargetWitnessV11"
        good = port / "Compat" / (name + ".lean")
        self.assertTrue(good.is_file())
        self.assertEqual(source_for(name, [port / "Compat", port / "Source", port], port), good)

    def test_critical_line_stages_exactly_four_and_fails_on_incomplete_input(self):
        from rh_pr63_sources import critical_sources, GAMMA
        src = self.project / "research/rh/aegis_source_4f93fff/lean"
        src.mkdir(parents=True)
        for name in GAMMA:
            (src / (name + ".lean.src")).write_text("-- 0 < c\n")
            (self.raw / (name + ".lean")).write_text("-- 1 < c\n")
        selected = critical_sources(self.project)
        self.assertEqual(len(set(GAMMA)), 4)
        for name in GAMMA:
            self.assertEqual(source_for(name, [selected, self.raw], self.project).read_text(), "-- 0 < c\n")
        (selected / "Other.lean").touch()
        with self.assertRaisesRegex(ValueError, "unexpected source"):
            critical_sources(self.project)
        (src / (GAMMA[-1] + ".lean.src")).unlink()
        with self.assertRaises(FileNotFoundError):
            critical_sources(self.project)

    def test_shared_plan_rejects_changed_root_or_transitive_fingerprint(self):
        old, new = self.project / "old", self.project / "new"
        old.write_text("Shared\tCompat/Shared.lean\tabc\tx\n")
        new.write_text(old.read_text() + "Window\tWindow.lean\tdef\ty\n")
        check_shared_modules(old, new)
        for change in ("Raw/Shared.lean\tabc\tx", "Compat/Shared.lean\tabc\tz",
                       "Compat/Shared.lean\tother\tx"):
            with self.subTest(change=change), self.assertRaisesRegex(ValueError, "Shared"):
                new.write_text("Shared\t" + change + "\n")
                check_shared_modules(old, new)
        new.write_text("Window\tWindow.lean\tdef\ty\n")
        with self.assertRaisesRegex(ValueError, "no shared modules"):
            check_shared_modules(old, new)
        new.write_text(old.read_text() * 2)
        with self.assertRaisesRegex(ValueError, "duplicate module"):
            check_shared_modules(old, new)

    def test_lean_integration_runs_in_pr606(self):
        root = Path(__file__).resolve().parents[1]
        flow = (root / ".github/workflows/aegis-pr606-fork-replay-v1.yml").read_text()
        self.assertLess(flow.index("lean --version"), flow.index("python3 scripts/rh_pr63_lean_tests.py -v"))
        self.assertIn('--targets-from "$SRC" --target V13Scratch', flow)
        self.assertIn('"$COMPAT" "$SRC" "$LOCAL" "$BASE"', flow)
        self.assertTrue((root / "scripts/rh_pr63_lean_tests.py").is_file())

    def test_window_callers_supply_the_initial_plan(self):
        root = Path(__file__).resolve().parents[1]
        for script, plan in (
            (".github/workflows/aegis-pr606-fork-replay-v1.yml", "$GITHUB_WORKSPACE/.pr606-order.txt"),
            (".github/workflows/aegis-rh-deepmind-target-direct-v1.yml",
             "$GITHUB_WORKSPACE/.deepmind-rh-order.txt"),
            ("scripts/rh_pr63_import_prebuild.sh", "$ORDER"),
        ):
            with self.subTest(script=script):
                lines = (root / script).read_text().splitlines()
                calls = [line for line in lines if "bash " in line and "rh_pr63_proved_window_prebuild.sh" in line]
                self.assertEqual(len(calls), 1)
                self.assertTrue(calls[0].endswith(f' "{plan}"'))
                self.assertTrue(any(f'> "{plan}"' in line for line in lines[:lines.index(calls[0])]))


if __name__ == "__main__":
    unittest.main()
