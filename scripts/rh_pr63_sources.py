# Copyright 2026 The Formal Conjectures Authors.
# SPDX-License-Identifier: Apache-2.0
"""Plan the PR63 prebuilds using Lean's import parser and PR606 source precedence."""
import argparse
import hashlib
import json
import os
from pathlib import Path
import subprocess


EXTERNAL = {"Init", "Lean", "Std", "Mathlib", "Aesop", "Batteries", "Qq",
            "Plausible", "ProofWidgets", "Lc", "Hadamard", "FunctionsOfOneComplexVariable"}


GAMMA = ("WeilFixedLineGammaFubiniV10", "WeilFixedLineGammaXSpaceV10",
         "WeilFixedLineGammaAssemblyV10", "WeilFixedLineCompletedGammaV10")
ARTIFACTS = (".olean", ".olean.private", ".olean.server", ".ir", ".ir.sig")


def critical_sources(project):
    """Stage the coherent c > 0 version. Never mix it with the c > 1 port."""
    src = project / "research/rh/aegis_source_4f93fff/lean"
    selected = {name: (src / (name + ".lean.src")).read_bytes() for name in GAMMA}
    stage = project / ".lake/rh-critical-line"
    stage.mkdir(parents=True, exist_ok=True)
    unexpected = {p.stem for p in stage.glob("*.lean")} - set(selected)
    if unexpected:
        raise ValueError(f"unexpected source in critical-line staging: {sorted(unexpected)}")
    for name, data in selected.items():
        if not data:
            raise ValueError(f"empty critical-line source {name}")
        (stage / (name + ".lean")).write_bytes(data)
    return stage


def source_for(module, roots, project):
    relative = Path(*module.split(".")).with_suffix(".lean")
    if "." in module:
        path = project / relative
        return path if path.is_file() else None
    return next((root / relative for root in roots if (root / relative).is_file()), None)


def dependency_graph(targets, roots, project):
    """Return postorder and exact source paths, retaining qualified module identities."""
    sources = {}
    deps = {}
    pending = list(targets)
    while pending:
        paths = []
        for name in pending:
            path = source_for(name, roots, project)
            if path is None:
                raise ValueError(f"missing source for {name}")
            sources[name] = path
            paths.append(path)
        headers = json.loads(subprocess.check_output(["lean", "--deps-json", *paths]))["imports"]
        new = {}
        for name, header in zip(pending, headers, strict=True):
            if header["errors"]:
                raise ValueError(f"{sources[name]}: {header['errors']}")
            deps[name] = []
            for item in header["result"]["imports"]:
                dep = item["module"]
                if source_for(dep, roots, project) is None:
                    if dep.split(".")[0] in EXTERNAL:
                        continue
                    raise ValueError(f"unresolved import {name} -> {dep}")
                if dep not in deps[name]:
                    deps[name].append(dep)
                if dep not in sources:
                    new[dep] = None
        pending = list(new)
    result, visiting, done = [], set(), set()
    def visit(name):
        if name in done:
            return
        if name in visiting:
            raise ValueError(f"import cycle at {name}")
        visiting.add(name)
        for dep in deps[name]:
            visit(dep)
        visiting.remove(name)
        done.add(name)
        result.append((name, sources[name]))
    for target in targets:
        visit(target)
    return result, deps


def plan(targets, roots, project):
    rows, imports = dependency_graph(targets, roots, project)
    context = hashlib.sha256(subprocess.check_output(["lean", "--version"]))
    for name in ("lean-toolchain", "lake-manifest.json", ".li/lake-manifest.json",
                 ".li/lakefile.lean", ".li/Hadamard/General/Factorization.lean"):
        path = project / name
        if path.is_file():
            context.update(hashlib.sha256(path.read_bytes()).digest())
    if (project / ".li/.git").exists():
        context.update(subprocess.check_output(["git", "-C", project / ".li", "rev-parse", "HEAD"]))
    fingerprints = {}
    for name, path in rows:
        source_sha = hashlib.sha256(path.read_bytes()).hexdigest()
        record = [context.hexdigest(), name, source_sha,
                  [(dep, fingerprints[dep]) for dep in imports[name]]]
        fingerprint = hashlib.sha256(json.dumps(record).encode()).hexdigest()
        fingerprints[name] = fingerprint
        yield name.replace(".", "/"), path, source_sha, fingerprint


def artifact_digest(obj):
    # The private/server data and IR belong to the same compilation as .olean.
    result = hashlib.sha256()
    for suffix in ARTIFACTS:
        path = obj.with_suffix(suffix)
        if path.is_file():
            result.update(suffix.encode() + hashlib.sha256(path.read_bytes()).digest())
    return result.hexdigest()


def provider_digest():
    """Hash the resolved Li provider binaries, including local rebuilds at the same pin."""
    result = hashlib.sha256()
    roots = [Path(p) for p in os.environ.get("LEAN_PATH", "").split(os.pathsep) if p]
    for prefix in ("Lc", "Hadamard", "FunctionsOfOneComplexVariable"):
        for root in roots:
            folder = root / prefix
            top = folder.with_suffix(".olean")
            if not (folder.is_dir() or top.is_file()):
                continue
            paths = sorted(folder.rglob("*.olean"))
            if top.is_file():
                paths.append(top)
            for path in paths:
                result.update(str(path.relative_to(root)).encode() + b"\0")
                result.update(artifact_digest(path).encode())
            break
    return result.hexdigest()


def check_shared_modules(previous, current):
    """Reject a change of source precedence before replacing any compiled artifact."""
    def entries(path):
        result = {}
        for line in path.read_text().splitlines():
            name, source, digest, closure = line.split("\t")
            if name in result:
                raise ValueError(f"duplicate module {name} in {path}")
            result[name] = (source, digest, closure)
        return result

    old, new = entries(previous), entries(current)
    common = old.keys() & new.keys()
    if not common:
        raise ValueError("no shared modules between initial and window plans")
    for name in sorted(common):
        if old[name] != new[name]:
            raise ValueError(f"source or dependency changed for {name}: {old[name]} -> {new[name]}")
    print(f"SHARED_MODULES_VERIFIED={len(common)}")


def compile_plan(order, out):
    provider_sha = provider_digest()
    compiled = reused = 0
    for line in order.read_text().splitlines():
        name, source, digest, closure_sha = line.split("\t")
        if hashlib.sha256(Path(source).read_bytes()).hexdigest() != digest:
            raise ValueError(f"source changed after planning: {source}")
        obj = out / (name + ".olean")
        stamp = out / (name + ".closure.sha256")
        if obj.is_file() and stamp.is_file():
            object_sha = artifact_digest(obj)
            if stamp.read_text().strip() == f"{closure_sha} {object_sha} {provider_sha}":
                reused += 1
                continue
        obj.parent.mkdir(parents=True, exist_ok=True)
        stamp.unlink(missing_ok=True)
        print(f"LEAN_COMPILE {name} {source}", flush=True)
        for suffix in ARTIFACTS:
            obj.with_suffix(suffix).unlink(missing_ok=True)
        subprocess.run(["lean", "--trust=0", "-o", obj, source], check=True)
        object_sha = artifact_digest(obj)
        stamp.write_text(f"{closure_sha} {object_sha} {provider_sha}\n")
        compiled += 1
    print(f"COMPILED={compiled} REUSED={reused}")


def main():
    p = argparse.ArgumentParser(description=__doc__)
    commands = p.add_subparsers(dest="command", required=True)
    planner = commands.add_parser("plan")
    planner.add_argument("--critical-line", action="store_true",
                         help="use the four c > 0 Gamma sources needed at c = 1/2")
    planner.add_argument("--target", action="append")
    planner.add_argument("--targets-from", type=Path, help="include every flat .lean module in this directory")
    planner.add_argument("roots", type=Path, nargs="+", help="highest priority first")
    build = commands.add_parser("compile")
    build.add_argument("order", type=Path)
    build.add_argument("out", type=Path)
    build.add_argument("--shared-with", type=Path,
                       help="require shared imports to have the same source and closure as the earlier plan")
    args = p.parse_args()
    if args.command == "compile":
        if args.shared_with:
            check_shared_modules(args.shared_with, args.order)
        compile_plan(args.order, args.out)
        return
    targets = []
    if args.targets_from:
        targets = sorted(path.stem for path in args.targets_from.glob("*.lean"))
        if not targets:
            p.error(f"no Lean modules in {args.targets_from}")
    targets.extend(args.target or [])
    if not targets:
        p.error("empty set of target modules")
    if args.critical_line:
        args.roots.insert(0, critical_sources(Path.cwd()))
    for row in plan(targets, args.roots, Path.cwd()):
        print(*row, sep="\t")


if __name__ == "__main__":
    main()
