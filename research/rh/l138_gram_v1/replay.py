#!/usr/bin/env python3
"""Replay the L138 allowance, signed submatrices and reflection bounds at the pinned PR 101 revision."""

import argparse
import hashlib
import json
import os
from pathlib import Path
import re
import shutil
import subprocess
import tarfile
import tempfile

HERE = Path(__file__).resolve().parent
PIN = "8ecbb8bad2418edb1aafaf90cf58caf83fc9d7e0"
TREE = "research/rh/checkpoints/20261202_window_l138_claude_v1/codex_l138"
MATHLIB = "0df444a360eaa60ab8c11dca51a86af692955474"
RUN = "47645691140"
ALLOW = "CvSL138AllowanceModelsClosedV2"
CORE = ["IntegerCheck", "CentreInterval", "CentredTransfer"]
NEW = ["CentreFast", "CentreRange", "CheckedPair", "PairGap", "Dominance", "Suffix", "Block",
       "Mirror", "MirrorGap", "MirrorDefect", "MirrorBasis", "MirrorRows"]
COUNTS = {"Dominance": 1, "Suffix": 1, "Block": 4, "MirrorBasis": 1}


def require(ok, message):
    if not ok:
        raise ValueError(message)


def digest(data):
    return hashlib.sha256(data).hexdigest()


def manifest(data):
    lines = [line.split() for line in data.decode().splitlines()]
    answer = {name: sha for sha, name in lines}
    require(len(answer) == len(lines), "duplicate digest record")
    return answer


def restore(inputs, target):
    """Read only flat, digest-bound Lean objects. Never unpack arbitrary member paths."""
    hashes = manifest((HERE / "release.sha256").read_bytes())
    expected_files = {"base", "final"} | {f"shard-{i}" for i in range(24)}
    require(set(hashes) == {f"release-{s}.tar.gz" for s in expected_files}, "release set")
    actual = {}
    expected = {}
    for filename, sha in hashes.items():
        arc = inputs / filename
        require(digest(arc.read_bytes()) == sha, f"wrong release asset {filename}")
        with tarfile.open(arc, "r:gz") as tar:
            for item in tar:
                if item.isfile() and item.name == "final/OLEANS.sha256":
                    expected = manifest(tar.extractfile(item).read())
                if not item.isfile() or not item.name.endswith(".olean"):
                    continue
                key = Path(item.name).name
                require(re.fullmatch(r"CvS[A-Za-z0-9_]+\.olean", key), key)
                require(key not in actual, f"duplicate {key}")
                data = tar.extractfile(item).read()
                actual[key] = digest(data)
                (target / key).write_bytes(data)
    require(len(actual) == 868 and actual == expected, "incomplete or mixed allowance modules")
    print(f"Verified all {len(actual)} objects from run {RUN}", flush=True)


def verify_block(repo):
    """Bind both directions of the small matrix to the actual PR 101 rows."""
    source = f"{PIN}:{TREE}/lean/generated/CvSL138Rows704V1.lean.src"
    data = subprocess.check_output(["git", "-C", repo, "show", source], text=True)
    expected = []
    rows = [line for line in data.splitlines() if line.startswith("def entries")]
    require(len(rows) == 15, "witness row count")
    for index, line in enumerate(rows, 704):
        require(line.startswith(f"def entries{index} : List Entry := "), "witness row order")
        values = re.findall(r"⟨(-?\d+), 1⟩", line)
        require(len(values) == 719, "witness width or radius")
        expected.append([int(n) for n in values[704:]])
    text = (HERE / "CvSL138SuffixV1.lean").read_text()
    literal = text.split("def data : List (List ℤ) := ", 1)[1].split("def m ", 1)[0]
    require(json.loads(literal) == expected, "suffix differs from witness")
    print("Verified 225 directed entries against the pinned 15 witness rows", flush=True)


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("inputs", type=Path, help="26 assets named in release.sha256")
    parser.add_argument("--repo", type=Path, default=Path.cwd(), help="Git checkout containing PIN")
    parser.add_argument("--project", type=Path, help="prepared Lake project with the same manifest")
    args = parser.parse_args()
    repo = args.repo.resolve()
    verify_block(repo)
    project = (args.project or repo).resolve()
    env = dict(os.environ, LEAN_NUM_THREADS="1")
    env.pop("LEAN_PATH", None)
    require((project / "lean-toolchain").read_text().strip() == "leanprover/lean4:v4.33.1",
            "Lean toolchain")
    require(digest((project / "lake-manifest.json").read_bytes()) ==
            "c8ffc0d59f492007162fe54c68396e4b9f2f305fcf69210a7fbaf0b18fcd8cd9", "Lake manifest")
    mathlib = project / ".lake/packages/mathlib"
    require(subprocess.check_output(["git", "-C", mathlib, "rev-parse", "HEAD"],
                                   text=True).strip() == MATHLIB, "Mathlib")
    lean_env = subprocess.check_output(["lake", "env", "printenv", "LEAN_PATH"],
                                       cwd=project, env=env, text=True).strip()
    tool_bin = Path(subprocess.check_output(["lake", "env", "lean", "--print-prefix"],
                                            cwd=project, env=env, text=True).strip()) / "bin"
    with tempfile.TemporaryDirectory(prefix="aegis-l138-") as td:
        work = Path(td)
        restore(args.inputs, work)
        env["LEAN_PATH"] = os.pathsep.join([str(work), lean_env])
        for module in CORE + NEW:
            name = f"CvSL138{module}V1"
            path = work / f"{name}.lean"
            if module in CORE:
                path.write_bytes(subprocess.check_output(
                    ["git", "-C", repo, "show", f"{PIN}:{TREE}/lean/{path.name}.src"]))
            else:
                shutil.copyfile(HERE / path.name, path)
            result = subprocess.run([tool_bin / "lean", "-j1", "--trust=0", "--tstack=65536",
                                     "-DwarningAsError=true", "-o", name + ".olean", path.name],
                                    cwd=work, env=env, text=True, stdout=subprocess.PIPE,
                                    stderr=subprocess.STDOUT)
            print(result.stdout, flush=True)
            result.check_returncode()
            if module in NEW:
                reports = re.findall(r"depends on axioms: \[([^\]]*)\]", result.stdout)
                require(len(reports) == COUNTS.get(module, 2), f"{name} axiom count")
                for report in reports:
                    require({s.strip() for s in report.split(",")} <=
                            {"propext", "Classical.choice", "Quot.sound"}, report)
        for name in [ALLOW] + [f"CvSL138{m}V1" for m in NEW]:
            subprocess.run([tool_bin / "leanchecker", "-v", name], check=True, cwd=work, env=env)


if __name__ == "__main__":
    main()
