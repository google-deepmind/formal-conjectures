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
"""Validate structural integrity of `extract_names` metadata JSON.

This complements `scripts/check_category_warnings.py` and Lean's compile-time
checks on `@[category]` and `@[AMS]` by verifying invariants on the JSON
consumed by `site/build.js`:

Blocking checks (exit code 1):
* Required fields exist with expected types and non-empty strings.
* No duplicate exact `(module, theorem)` pairs.
* No duplicate guillemet-stripped `(displayModule, displayTheorem)` pairs.
* Every module begins with `FormalConjectures.` and names a collection segment.
* When `--repo-root` is given, each collection directory and `.lean` source file
  exists on disk (preserving dots inside `«...»` guillemets).
* Every entry in `formalProofs` is an object with non-empty `kind` and an
  http/https `link` URL containing a host and no whitespace.

Advisory checks (reported in the summary without failing CI):
* When `--repo-root` is given and `site/build.js` exists, collections present
  in the extraction that are not yet listed in `SOURCE_COLLECTIONS`.

Usage:
  python3 scripts/check_metadata_integrity.py --repo-root . site/data/conjectures.json
"""

import argparse
from collections import Counter
import json
import os
import pathlib
import re
import sys
import urllib.parse

from check_category_warnings import DataError, module_to_path, split_module, summarise

NON_EMPTY_STR_FIELDS = ("theorem", "module", "category")
LIST_FIELDS = ("subjects", "formalProofs")
BOOL_FIELDS = ("hasSorryFreeProof",)

BLOCKING_CODES = {
    "duplicate_theorem": "duplicate `(module, theorem)` entry",
    "duplicate_display_id": "duplicate guillemet-stripped `(displayModule, displayTheorem)` entry",
    "invalid_module_prefix": "module name must start with `FormalConjectures.<Collection>`",
    "missing_collection_dir": "collection directory does not exist under `FormalConjectures/`",
    "missing_source_file": "source `.lean` file does not exist",
    "invalid_formal_proof": "invalid `formalProofs` entry",
}

ADVISORY_CODES = {
    "unlisted_site_collection": "collection is not listed in `site/build.js` `SOURCE_COLLECTIONS`",
}

SOURCE_COLLECTIONS_RE = re.compile(
    r"const\s+SOURCE_COLLECTIONS\s*=\s*\{(?P<body>.*?)\n\};",
    re.DOTALL,
)
COLLECTION_KEY_RE = re.compile(r"^\s*([A-Za-z_][A-Za-z0-9_]*)\s*:", re.MULTILINE)


def parse_site_collections(build_js_path):
    """Extract the key set of `SOURCE_COLLECTIONS` from `site/build.js`."""
    try:
        text = pathlib.Path(build_js_path).read_text(encoding="utf-8")
    except (OSError, UnicodeDecodeError) as error:
        raise DataError(f"cannot read {build_js_path}: {error}")
    match = SOURCE_COLLECTIONS_RE.search(text)
    if not match:
        raise DataError(f"{build_js_path}: could not locate `SOURCE_COLLECTIONS` object")
    keys = set(COLLECTION_KEY_RE.findall(match.group("body")))
    if not keys:
        raise DataError(f"{build_js_path}: `SOURCE_COLLECTIONS` has no keys")
    return keys


def strip_guillemets(name):
    """Match `site/build.js` display normalization."""
    return name.replace("«", "").replace("»", "")


def is_valid_http_url(value):
    """Return True iff `value` is an http/https URL with a netloc and no whitespace."""
    if not isinstance(value, str) or not value:
        return False
    if any(ch.isspace() for ch in value):
        return False
    try:
        parsed = urllib.parse.urlparse(value)
    except ValueError:
        return False
    return parsed.scheme in ("http", "https") and bool(parsed.netloc)


def validate_problems(problems, source, repo_root=None):
    """Validate `problems` and return `(blocking_findings, advisory_collections)`.

    Each blocking finding is a `(code, module, theorem, detail)` tuple.
    `advisory_collections` maps unlisted collection names to conjecture counts.
    """
    root = pathlib.Path(repo_root) if repo_root is not None else None
    site_collections = None
    if root is not None:
        build_js = root / "site" / "build.js"
        if build_js.is_file():
            site_collections = parse_site_collections(build_js)

    blocking = []
    unlisted_counts = Counter()
    seen_exact = {}
    seen_display = {}

    for index, problem in enumerate(problems):
        if not isinstance(problem, dict):
            raise DataError(f"{source}: entry {index} is not an object")
        for field in NON_EMPTY_STR_FIELDS:
            value = problem.get(field)
            if field not in problem:
                raise DataError(f"{source}: entry {index} has no `{field}`")
            if not isinstance(value, str) or not value.strip():
                raise DataError(
                    f"{source}: entry {index} has a `{field}` that is not a non-empty str")
        for field in LIST_FIELDS:
            if field not in problem:
                raise DataError(f"{source}: entry {index} has no `{field}`")
            if not isinstance(problem[field], list):
                raise DataError(
                    f"{source}: entry {index} has a `{field}` that is not list")
        for field in BOOL_FIELDS:
            if field not in problem:
                raise DataError(f"{source}: entry {index} has no `{field}`")
            if not isinstance(problem[field], bool):
                raise DataError(
                    f"{source}: entry {index} has a `{field}` that is not bool")

        theorem = problem["theorem"]
        module = problem["module"]

        # 1. Exact duplicate `(module, theorem)` check.
        exact_key = (module, theorem)
        if exact_key in seen_exact:
            blocking.append((
                "duplicate_theorem",
                module,
                theorem,
                f"{theorem} in {module} duplicates entry {seen_exact[exact_key]}",
            ))
        else:
            seen_exact[exact_key] = index

        # 2. Display-ID collision check (after guillemet stripping).
        display_key = (strip_guillemets(module), strip_guillemets(theorem))
        if display_key in seen_display:
            prev_module, prev_theorem = seen_display[display_key]
            if (prev_module, prev_theorem) != exact_key:
                blocking.append((
                    "duplicate_display_id",
                    module,
                    theorem,
                    f"{theorem} in {module} collides on display ID with "
                    f"{prev_theorem} in {prev_module}",
                ))
        else:
            seen_display[display_key] = exact_key

        # 3. Module prefix & collection check.
        parts = split_module(module)
        if len(parts) < 2 or parts[0] != "FormalConjectures" or not parts[1]:
            blocking.append((
                "invalid_module_prefix",
                module,
                theorem,
                f"{theorem} has invalid module name `{module}`",
            ))
        else:
            collection = parts[1]
            if root is not None:
                collection_dir = root / "FormalConjectures" / collection
                if not collection_dir.is_dir():
                    blocking.append((
                        "missing_collection_dir",
                        module,
                        theorem,
                        f"{theorem} references missing collection directory "
                        f"`FormalConjectures/{collection}`",
                    ))
                if site_collections is not None and collection not in site_collections:
                    unlisted_counts[collection] += 1

        # 4. Source file existence check.
        if root is not None and len(parts) >= 2 and parts[0] == "FormalConjectures":
            rel_path = module_to_path(module)
            if not (root / rel_path).is_file():
                blocking.append((
                    "missing_source_file",
                    module,
                    theorem,
                    f"{theorem} references missing file `{rel_path}`",
                ))

        # 5. `formalProofs` schema & URL validation.
        for fp_index, fp in enumerate(problem["formalProofs"]):
            if not isinstance(fp, dict):
                blocking.append((
                    "invalid_formal_proof",
                    module,
                    theorem,
                    f"{theorem}: formalProofs[{fp_index}] is not an object",
                ))
                continue
            kind = fp.get("kind")
            if not isinstance(kind, str) or not kind.strip():
                blocking.append((
                    "invalid_formal_proof",
                    module,
                    theorem,
                    f"{theorem}: formalProofs[{fp_index}] missing non-empty `kind`",
                ))
            link = fp.get("link")
            if not is_valid_http_url(link):
                blocking.append((
                    "invalid_formal_proof",
                    module,
                    theorem,
                    f"{theorem}: formalProofs[{fp_index}] has invalid `link` {link!r}",
                ))

    return blocking, dict(sorted(unlisted_counts.items()))


def load_and_validate(path, repo_root=None):
    """Read `extract_names` JSON at `path` and validate metadata invariants."""
    try:
        text = pathlib.Path(path).read_text(encoding="utf-8")
    except (OSError, UnicodeDecodeError) as error:
        raise DataError(f"cannot read {path}: {error}")
    try:
        raw = json.loads(text)
    except json.JSONDecodeError as error:
        raise DataError(f"{path} is not valid JSON: {error}")
    if not isinstance(raw, dict):
        raise DataError(f"{path} is not a JSON object")
    problems = raw.get("problems")
    if not isinstance(problems, list):
        raise DataError(f"{path} has no `problems` list")
    blocking, unlisted = validate_problems(problems, path, repo_root=repo_root)
    return len(problems), blocking, unlisted


def annotate(level, code, module, detail):
    """Emit a GitHub Actions workflow annotation attached to `module`'s file."""
    print(f"::{level} file={module_to_path(module)},title={code}::{detail}")


def report(total_problems, blocking, unlisted):
    counts = Counter(item[0] for item in blocking)
    lines = ["### Metadata integrity checks", ""]
    lines.append(f"Checked **{total_problems}** problem entries.")
    lines.append("")
    lines.append("| Check | Status | Count |")
    lines.append("| --- | --- | ---: |")
    for code in BLOCKING_CODES:
        lines.append(f"| `{code}` | blocking | {counts[code]} |")
    lines.append(f"| `unlisted_site_collection` | advisory | {len(unlisted)} |")
    if unlisted:
        lines.append("")
        lines.append("Advisory — collections present in metadata but missing from "
                     "`site/build.js` `SOURCE_COLLECTIONS`:")
        for name, count in unlisted.items():
            lines.append(f"- `{name}` ({count} problem(s))")
    return lines


def main(argv=None):
    parser = argparse.ArgumentParser(description=__doc__.splitlines()[0])
    parser.add_argument("extraction",
                        help="the JSON written by `lake exe extract_names`")
    parser.add_argument("--repo-root", default=None,
                        help="repository root for verifying collection dirs, "
                             "source files, and `site/build.js` collections")
    args = parser.parse_args(argv)

    try:
        total, blocking, unlisted = load_and_validate(
            args.extraction, repo_root=args.repo_root)
    except DataError as error:
        print(f"::error::{error}")
        return 2

    summarise(report(total, blocking, unlisted))
    counts = Counter(item[0] for item in blocking)
    for code in BLOCKING_CODES:
        print(f"{code}: {counts[code]}")
    print(f"unlisted_site_collection: {len(unlisted)}")

    for code, module, _, detail in blocking:
        annotate("error", code, module, detail)
    if blocking:
        summarise(["", f"**Failing**: {len(blocking)} metadata integrity error(s)."])
        return 1

    return 0


if __name__ == "__main__":
    sys.exit(main())
