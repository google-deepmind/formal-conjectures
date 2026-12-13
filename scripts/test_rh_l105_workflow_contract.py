# Copyright 2026 The Formal Conjectures Authors.
# SPDX-License-Identifier: Apache-2.0
"""Offline, fail-closed regression tests for exact-head L105 CI construction."""

from pathlib import Path
import hashlib
import json
import re
import subprocess
import sys
import tempfile
import textwrap
import unittest

from rh_pr63_sources import source_for

WORKFLOW = (
    Path(__file__).resolve().parents[1]
    / ".github/workflows/rh-krein-l105-coefficient-binding.yml"
)
HEAD_REF = "$" + "{{ env.L105_SOURCE_SHA }}"
HEAD_EXPRESSION = "$" + "{{ github.event.pull_request.head.sha || github.sha }}"
SHARDS = 12
BATCHES = 75


def shard_indices(shard: int) -> tuple[int, ...]:
    if not 0 <= shard < SHARDS:
        raise ValueError("L105_SHARD_OUT_OF_RANGE")
    return tuple(range(shard, BATCHES, SHARDS))


class L105WorkflowContractTests(unittest.TestCase):
    @classmethod
    def setUpClass(cls):
        cls.source = WORKFLOW.read_text(encoding="utf-8")

    def test_exact_head_both_event_modes(self):
        s = self.source
        self.assertIn("  push:\n", s)
        self.assertIn("  pull_request:\n", s)
        self.assertIn("      - 'integration/rh-proof-spine-main-root-v1'", s)
        self.assertIn("  L105_SOURCE_SHA: " + HEAD_EXPRESSION, s)
        self.assertEqual(s.count("ref: " + HEAD_REF), 4)
        self.assertNotIn("$GITHUB_SHA", s)
        # Synthetic PR merge commits cannot contaminate artifact identities.
        self.assertEqual(s.count("github.sha"), 1)

    def test_full_job_dependency_graph(self):
        s = self.source.split("\njobs:\n", 1)[1]
        jobs = re.findall(r"(?m)^  ([a-z][a-z0-9-]+):\s*$", s)
        self.assertEqual(
            jobs, ["data-rebind", "kernel-base", "kernel-batches", "kernel-replay"]
        )
        self.assertIn("needs: data-rebind", s)
        self.assertIn("needs: [data-rebind, kernel-base]", s)
        self.assertIn("needs: [data-rebind, kernel-base, kernel-batches]", s)
        self.assertIn("fail-fast: false", s)
        self.assertIn("max-parallel: 4", s)

    def test_shard_partition_is_total_and_disjoint(self):
        self.assertEqual(
            sorted(i for shard in range(SHARDS) for i in shard_indices(shard)),
            list(range(BATCHES)),
        )
        self.assertEqual([len(shard_indices(i)) for i in range(SHARDS)],
                         [7] * 3 + [6] * 9)
        with self.assertRaises(ValueError):
            shard_indices(-1)
        with self.assertRaises(ValueError):
            shard_indices(SHARDS)
        self.assertIn(
            "shard: [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11]", self.source
        )
        self.assertEqual(self.source.count("i<75; i+=12"), 2)

    def test_split_modules_precede_their_joins_on_the_correct_shards(self):
        # Execute both actual shell loops without invoking Lean or the network.
        loops = re.findall(r"(?ms)^ +modules=\(\)\n +for .*?^ +done$", self.source)
        self.assertEqual(len(loops), 2)
        for shard in range(SHARDS):
            names = []
            for i in shard_indices(shard):
                batch = f"RHKreinL105Batch{i:03d}"
                names.extend(f"{batch}p{j}" for j in range({7: 12, 8: 5}.get(i, 0)))
                names.append(batch)
            for loop in loops:
                script = f"set -eu\nshard={shard}\nL105_SHARD={shard}\n" + loop
                script += '\n' + r'printf "%s\n" "${modules[@]}"'
                result = subprocess.check_output(["bash", "-c", script], text=True)
                self.assertEqual(result.splitlines(), names)

    def test_split_source_manifest_rejects_a_missing_submodule(self):
        # Both the common job and every consuming shard verify the full set.
        checks = re.findall(r"(?ms)^ +from pathlib import Path\n +(?:import hashlib\n +)?"
                            r"root=Path\('evidence-l105/generated'\).*?^ +PY$", self.source)
        self.assertEqual(len(checks), 2)
        with tempfile.TemporaryDirectory() as tmp:
            root = Path(tmp) / "evidence-l105/generated"
            root.mkdir(parents=True)
            names = [f"RHKreinL105Batch{i:03d}.lean" for i in range(116)]
            names.extend(f"RHKreinL105Batch{i:03d}p{j}.lean"
                         for i, n in ((7, 12), (8, 5)) for j in range(n))
            names += ["design105F.json", "batches105.json", "RHKreinL105AllV1.lean"]
            manifest = []
            for name in names:
                (root / name).write_text(name)
                manifest.append(f"{hashlib.sha256(name.encode()).hexdigest()}  {name}\n")
            (root / "source-sha256.txt").write_text("".join(manifest))
            for check in checks:
                code = "import hashlib\n" + textwrap.dedent(check.rsplit("\n", 1)[0])
                def verify():
                    return subprocess.run([sys.executable, "-c", code], cwd=tmp,
                                          capture_output=True, text=True)
                result = verify()
                self.assertEqual(result.returncode, 0, result.stderr)
                part = root / "RHKreinL105Batch007p11.lean"
                part.unlink()
                self.assertNotEqual(verify().returncode, 0)
                part.write_text("stale")
                self.assertNotEqual(verify().returncode, 0)
                part.write_text(part.name)

    def test_source_and_binary_provenance(self):
        s = self.source
        self.assertIn("L105_GENERATED_HASH_BINDING=136/136", s)
        self.assertIn("L105_SHARD_SOURCE_HASHES=136/136_PASS", s)
        self.assertIn("L105_BATCH_SOURCE_MISMATCH", s)
        self.assertEqual(s.count("for i in range(116)"), 2)
        self.assertIn("L105_PREFIX_BATCHES=75_OF_75_OLEANS_PRESENT", s)
        self.assertEqual(s.count('test -s "$OUT/RHKreinL105SignedTailV1.olean"'), 2)
        self.assertIn("L105_SHARDS=12_OF_12_SHA256_VERIFIED", s)
        self.assertGreaterEqual(s.count("sha256sum -c olean-sha256.txt"), 2)
        self.assertIn("L105_SUBMODULES=17_OF_17_OLEANS_PRESENT", s)
        self.assertIn("research/rh/krein_L105_v1/tools/split.py)", s)
        self.assertLess(s.index('python3 "$TOOLS/gen105.py" 200'),
                        s.index('python3 "$TOOLS/resplit.py" --heavy-cells'))
        self.assertLess(s.index('python3 "$TOOLS/resplit.py" --heavy-cells'),
                        s.index('python3 "$TOOLS/genall105.py" --signed-tail'))

    def test_exact_checkout_dependency_keeps_qualified_name(self):
        # Job 150054378701 failed when this import was flattened.
        repo = WORKFLOW.parents[2]
        consumer = repo / "AEGISOverlay/RHMultiGeneratorComplementarityV1.lean"
        name = "FormalConjectures.Millennium.RHSnowflakeLog23"
        self.assertIn("import " + name, consumer.read_text().splitlines())
        expected = repo / "FormalConjectures/Millennium/RHSnowflakeLog23.lean"
        self.assertEqual(source_for(name, [consumer.parent], repo), expected)
        with tempfile.TemporaryDirectory() as tmp:
            self.assertIsNone(source_for(name, [expected.parent], Path(tmp)))

    def test_shared_sources_match_the_consolidated_manifest(self):
        repo = WORKFLOW.parents[2]
        pins = json.loads((repo / "research/rh/consolidated_v1/manifest.json").read_text())
        shared = {e["module"]: e for e in pins if e["path"].startswith("research/rh/krein_L105_v1/")}
        for name in ("RHKreinL105AllV1", "RHWindowL105FinalV1"):
            self.assertIn(name, shared)
        for item in shared.values():
            source = repo / item["path"]
            self.assertEqual(hashlib.sha256(source.read_bytes()).hexdigest(), item["sha256"], str(source))
        self.assertIn('SIGNED="$ROOT/signed/RHKreinL105AllV1.lean"', self.source)
        self.assertIn('"$GEN" "$L105" "$REFLECTIVE"', self.source)

    def test_signed_generator_checks_prefix_and_boundary(self):
        self.assertIn('python3 "$TOOLS/genall105.py" --signed-tail', self.source)
        src = WORKFLOW.parents[2] / "research/rh/krein_L105_v1"
        with tempfile.TemporaryDirectory() as tmp:
            root = Path(tmp)
            tools = root / "tools"
            tools.mkdir()
            for file in ("tools/genall105.py", "RHKreinHatAtV1.lean"):
                (root / file).write_bytes((src / file).read_bytes())
            # Synthetic manifest only. No Lean or reconstruction of proof data.
            batches = [[f"RHKreinL105Batch{i:03d}", [i]] for i in range(116)]
            batches[74][1] = list(range(74, 207))
            for i in range(75, 116):
                batches[i][1] = [i + 132]
            design = [{} for _ in range(248)]
            design[206]["hi"] = design[207]["lo"] = "2351/10"

            def generate():
                (tools / "batches105.json").write_text(json.dumps(batches))
                (tools / "design105F.json").write_text(json.dumps(design))
                return subprocess.run([sys.executable, tools / "genall105.py", "--signed-tail"],
                                      cwd=root, capture_output=True, text=True)

            original = root / "RHKreinL105AllV1.lean"
            original.write_text("-- historical assembly")
            ok = generate()
            self.assertEqual(ok.returncode, 0, ok.stderr)
            self.assertEqual(original.read_text(), "-- historical assembly")
            assembly = (root / "signed/RHKreinL105AllV1.lean").read_text()
            self.assertEqual(re.findall(r"^import (RHKreinL105Batch.*)$", assembly, re.M),
                             [name for name, _ in batches[:BATCHES]])
            self.assertIn("import RHKreinL105SignedTailV1", assembly.splitlines())
            self.assertIn("AEGIS.L105SignedTail.finite_of_prefix ", assembly)
            design[207]["lo"] = "2352/10"
            gap = generate()
            self.assertNotEqual(gap.returncode, 0)
            self.assertIn("L105_SIGNED_CUTOFF_MISMATCH", gap.stderr)
            design[207]["lo"] = "2351/10"
            batches[74][1].pop()
            missing = generate()
            self.assertNotEqual(missing.returncode, 0)
            self.assertIn("L105_SIGNED_PREFIX_MISMATCH", missing.stderr)

    def test_documented_generation_matches_workflow(self):
        root = WORKFLOW.parents[2] / "research/rh/krein_L105_v1"
        readme = (root / "README.md").read_text()
        commands = re.findall(r'^python3 tools/(.*)$', readme, re.MULTILINE)
        steps = re.findall(r'python3 "\$TOOLS/([^"]+)"([^|\n]*)\| tee evidence-l105/', self.source)
        self.assertTrue(steps)
        self.assertEqual(commands, [(tool + args).strip() for tool, args in steps])

    def test_closed_window_uses_both_predecessors(self):
        root = WORKFLOW.parents[2] / "research/rh/krein_L105_v1"
        imports = (root / "RHWindowL105ClosedV1.lean").read_text().splitlines()
        self.assertIn("import RHKreinClosedV1", imports)
        self.assertIn("import RHWindowL105FinalV1", imports)
        base, final = self.source.split("\n  kernel-replay:\n", 1)
        self.assertIn("RHKreinL105SignedTailV1 RHKreinClosedV1; do", base)
        order = [
            'lean --trust=0 -o "$OUT/RHWindowL105FinalV1.olean"',
            'test -s "$OUT/RHKreinClosedV1.olean"',
            '-o "$OUT/RHWindowL105ClosedV1.olean"',
            'import RHWindowL105ClosedV1',
            '#print axioms AEGIS.RHKreinL105AllV1.fcert_finite',
            '#print axioms AEGIS.RHWindowL105ClosedV1.quadratic_eq_integral',
            '#print axioms AEGIS.RHWindowL105ClosedV1.window_le',
            'leanchecker -v RHWindowL105ClosedV1',
            'WINDOW_LE_21_OVER_40=PROVED',
            'WINDOWS_L_GT_21_OVER_40=OPEN',
        ]
        positions = [final.index(step) for step in order]
        self.assertEqual(positions, sorted(positions))

    def test_import_path_and_kernel_enforcement(self):
        s = self.source
        self.assertEqual(s.count("      - 'scripts/rh_pr63_sources.py'"), 2)
        self.assertIn("python3 scripts/rh_pr63_sources.py plan --critical-line", s)
        self.assertIn("--target RHKreinL105SignedTailV1 --target RHWindowL105ClosedV1", s)
        self.assertIn('"$GEN" "$L105" "$REFLECTIVE" "$OVERLAY" "$COMPAT" "$SRC" "$L105SRC"', s)
        self.assertIn("RHKreinL105Batch[0-9][0-9][0-9](p[0-9]+)?|RHKreinL105AllV1|RHWindowL105FinalV1|RHWindowL105ClosedV1)$", s)
        self.assertIn('python3 scripts/rh_pr63_sources.py compile .lake/l105-common.txt "$OUT"', s)
        self.assertIn('leanchecker -v "$module"', s)
        self.assertIn("for module in WeilFixedLineGammaFubiniV10 WeilFixedLineGammaAssemblyV10", s)
        self.assertIn("WeilFixedLineGammaXSpaceV10 WeilFixedLineCompletedGammaV10", s)
        self.assertIn("WeilCriticalLineArchV1 WeilCriticalLineKreinFormV1 RHKreinL105SignedTailV1", s)
        self.assertIn("#print axioms AEGIS.L105SignedTail.finite_of_prefix", s)
        self.assertIn("#print axioms AEGIS.L105SignedTail.signed_tail_from_2351_over_10", s)
        self.assertIn('lean -j1 --trust=0 -o "$OUT/$name.olean" "$GEN/$name.lean"', s)
        self.assertIn('lean --trust=0 -o "$OUT/RHKreinL105AllV1.olean"', s)
        self.assertIn('lean --trust=0 -o "$OUT/RHWindowL105FinalV1.olean"', s)
        self.assertEqual(s.count("#print axioms AEGIS.RHWindowL105FinalV1."), 2)
        self.assertIn("#print axioms AEGIS.RHKreinL105AllV1.zero_quadratic_nonneg_width_21_20", s)
        self.assertIn("leanchecker -v RHKreinL105AllV1", s)
        self.assertIn("leanchecker -v RHWindowL105FinalV1", s)
        self.assertIn("python3 scripts/verify_rh_overlay_axioms.py /tmp/RHL105Axioms.lean evidence-l105/replay/axioms.log", s)
        self.assertIn("if grep -R -n -E 'sorryAx|declaration uses .sorry.|error:'", s)
        final = s.split("\n  kernel-replay:\n", 1)[1]
        self.assertLess(
            final.index("lean /tmp/RHL105Axioms.lean"),
            final.index("L105_BATCH_KERNEL_REPLAY=PASS"),
        )


if __name__ == "__main__":
    unittest.main()
