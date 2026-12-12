# Copyright 2026 The Formal Conjectures Authors.
# SPDX-License-Identifier: Apache-2.0
"""Regression cases for source selection in the PR606 and proved-window workflows."""
from pathlib import Path
import subprocess
import sys
import tempfile
import unittest

from rh_pr63_sources import dependency_graph, source_for


class SourceSelection(unittest.TestCase):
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

    def test_checked_in_shadow(self):
        port = Path(__file__).resolve().parents[1] / "AegisRH/PR606"
        name = "RestrictedWeilCriterionTargetWitnessV11"
        good = port / "Compat" / (name + ".lean")
        self.assertTrue(good.is_file())
        self.assertEqual(source_for(name, [port / "Compat", port / "Source", port], port), good)

    def test_multiple_roots_qualified_names_and_real_lean_headers(self):
        (self.raw / "Top.lean").write_text("module\npublic import Middle\nimport Overlay.Leaf\n")
        (self.raw / "Middle.lean").write_text("import Removed\n")
        (self.compat / "Middle.lean").write_text("/- nested /- import Ghost -/ -/\nimport Leaf\n")
        (self.raw / "Leaf.lean").touch()
        q = self.project / "Overlay" / "Leaf.lean"
        q.parent.mkdir()
        q.touch()
        rows, _ = dependency_graph(["Top", "Leaf"], self.roots, self.project)
        self.assertEqual(rows, [("Leaf", self.raw / "Leaf.lean"),
                                ("Middle", self.compat / "Middle.lean"),
                                ("Overlay.Leaf", q), ("Top", self.raw / "Top.lean")])

    def test_missing_qualified_import_cannot_fall_back_to_flat_file(self):
        (self.raw / "Top.lean").write_text("import Overlay.Leaf\n")
        (self.raw / "Leaf.lean").touch()
        with self.assertRaisesRegex(ValueError, "Top -> Overlay.Leaf"):
            dependency_graph(["Top"], self.roots, self.project)

    def test_namespace_in_output_and_changed_dependency(self):
        q = self.project / "Overlay" / "Leaf.lean"
        q.parent.mkdir()
        q.touch()
        (self.raw / "Top.lean").write_text("import Overlay.Leaf\n")
        out = self.project / "out"
        script = str(Path(__file__).with_name("rh_pr63_sources.py").resolve())
        order = self.project / "plan.tsv"
        def run():
            import os
            env = dict(os.environ, LEAN_PATH=str(out))
            with order.open("w") as f:
                subprocess.run([sys.executable, script, "plan", "--target", "Overlay.Leaf",
                                "--target", "Top", str(self.raw)], stdout=f,
                               cwd=self.project, env=env, check=True)
            return subprocess.check_output([sys.executable, script, "compile", str(order), str(out)],
                                           cwd=self.project, env=env, text=True)
        self.assertIn("COMPILED=2 REUSED=0", run())
        self.assertEqual([l.split("\t")[0] for l in order.read_text().splitlines()],
                         ["Overlay/Leaf", "Top"])
        self.assertIn("COMPILED=0 REUSED=2", run())
        q.write_text("-- changed dependency\n")
        self.assertIn("COMPILED=2 REUSED=0", run())
        (out / "Top.olean").write_bytes(b"changed object")
        self.assertIn("COMPILED=1 REUSED=1", run())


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

    def test_changed_provider_invalidates_consumer(self):
        import os
        script = Path(__file__).with_name("rh_pr63_sources.py").resolve()
        provider = self.project / "external/Lc"
        provider.mkdir(parents=True)
        env = dict(os.environ, LEAN_PATH=os.pathsep.join(["out", "external"]))
        def run(*cmd, check=True):
            return subprocess.run(cmd, env=env, cwd=self.project, capture_output=True,
                                  text=True, check=check)
        (self.raw / "Consumer.lean").write_text("import Lc.Input\ntheorem consumer : n = 1 := rfl\n")
        for value in (1, 2):
            (provider / "Input.lean").write_text(f"def n : Nat := {value}\n")
            run("lean", "-o", "external/Lc/Input.olean", "external/Lc/Input.lean")
            plan = run(sys.executable, script, "plan", "--target", "Consumer", "Raw")
            (self.project / "plan.tsv").write_text(plan.stdout)
            result = run(sys.executable, script, "compile", "plan.tsv", "out", check=False)
            self.assertIn("LEAN_COMPILE Consumer", result.stdout)
            if value == 1:
                self.assertEqual(result.returncode, 0)
            else:
                self.assertNotEqual(result.returncode, 0)
                self.assertFalse((self.project / "out/Consumer.closure.sha256").exists())

    def test_removed_module_sidecar_forces_rebuild(self):
        import os
        script = Path(__file__).with_name("rh_pr63_sources.py").resolve()
        env = dict(os.environ, LEAN_PATH="out")
        def run(*args):
            return subprocess.check_output([sys.executable, script, *args], env=env,
                                           cwd=self.project, text=True)
        (self.raw / "Public.lean").write_text("module\npublic def x : Nat := 1\nprivate def y : Nat := 3\n")
        (self.project / "plan.tsv").write_text(run("plan", "--target", "Public", "Raw"))
        self.assertIn("COMPILED=1", run("compile", "plan.tsv", "out"))
        sidecar = self.project / "out/Public.olean.private"
        sidecar.unlink()
        self.assertIn("COMPILED=1", run("compile", "plan.tsv", "out"))
        self.assertTrue(sidecar.is_file())


if __name__ == "__main__":
    unittest.main()
