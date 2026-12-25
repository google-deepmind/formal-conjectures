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
* Required fields exist with expected types and non-empty strings without
  ASCII control characters (`formalProofs` is optional because
  `extract_names.lean` omits it when empty; when present it must be a list).
* No duplicate exact `(module, theorem)` pairs.
* No duplicate guillemet-stripped `(displayModule, displayTheorem)` pairs.
* Every module begins with `FormalConjectures.<Collection>` with balanced
  guillemets and safe non-empty path segments.
* When `--repo-root` is given, each collection directory and `.lean` source file
  exists on disk under `FormalConjectures/` (preserving dots inside `«...»`
  guillemets and rejecting path traversal).
* Every entry in `formalProofs` is an object with a valid `kind`, an
  http/https `link` URL containing a valid host/port and no whitespace, control
  characters, or backslashes in netloc, and (if present) a `conditions` list of
  non-empty strings without control characters.

Advisory checks (reported in the summary without failing CI):
* When `--repo-root` is given and `site/build.js` exists, existing collections
  present in the extraction that are not yet listed in `SOURCE_COLLECTIONS`.

Usage:
  python3 scripts/check_metadata_integrity.py --repo-root . site/data/conjectures.json
"""

import argparse
from collections import Counter
import json
import pathlib
import re
import sys
import urllib.parse

from check_category_warnings import DataError, module_to_path, split_module, summarise

NON_EMPTY_STR_FIELDS = ("theorem", "module", "category")
LIST_FIELDS = ("subjects",)
BOOL_FIELDS = ("hasSorryFreeProof",)
VALID_FORMAL_PROOF_KINDS = frozenset({"formal_conjectures", "lean4", "other_system"})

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

SOURCE_COLLECTIONS_START_RE = re.compile(r"\bconst\s+SOURCE_COLLECTIONS\s*=\s*\{")
JS_IDENT_RE = re.compile(r"[A-Za-z_$][A-Za-z0-9_$]*")


def _has_control_chars(value):
    return any(ord(ch) < 0x20 or ord(ch) == 0x7F for ch in value)


def _reject_json_constant(value):
    raise ValueError(f"invalid JSON constant: {value}")


def _escape_annotation_data(value):
    return (
        str(value)
        .replace("%", "%25")
        .replace("\r", "%0D")
        .replace("\n", "%0A")
    )


def _escape_annotation_property(value):
    return (
        _escape_annotation_data(value)
        .replace(":", "%3A")
        .replace(",", "%2C")
    )


def _skip_ws_and_comments(text, i, build_js_path):
    """Advance past whitespace and JS comments starting at `i`."""
    n = len(text)
    while i < n:
        ch = text[i]
        if ch.isspace():
            i += 1
        elif text.startswith("//", i):
            nl = text.find("\n", i + 2)
            i = n if nl == -1 else nl + 1
        elif text.startswith("/*", i):
            end = text.find("*/", i + 2)
            if end == -1:
                raise DataError(
                    f"{build_js_path}: unclosed block comment in `SOURCE_COLLECTIONS`"
                )
            i = end + 2
        else:
            break
    return i


def _read_js_string(text, i, build_js_path):
    """Read a JS string literal starting at `i`, returning `(value, next_index)`."""
    quote = text[i]
    i += 1
    n = len(text)
    chars = []
    while i < n:
        ch = text[i]
        if ch == "\\":
            if i + 1 >= n:
                raise DataError(
                    f"{build_js_path}: unclosed string escape in `SOURCE_COLLECTIONS`"
                )
            chars.append(text[i + 1])
            i += 2
        elif ch == quote:
            return "".join(chars), i + 1
        else:
            chars.append(ch)
            i += 1
    raise DataError(
        f"{build_js_path}: unclosed string literal in `SOURCE_COLLECTIONS`"
    )


def parse_site_collections(build_js_path):
    """Extract the top-level key set of `SOURCE_COLLECTIONS` from `site/build.js`."""
    try:
        text = pathlib.Path(build_js_path).read_text(encoding="utf-8")
    except (OSError, UnicodeDecodeError) as error:
        raise DataError(f"cannot read {build_js_path}: {error}")
    match = SOURCE_COLLECTIONS_START_RE.search(text)
    if not match:
        raise DataError(f"{build_js_path}: could not locate `SOURCE_COLLECTIONS` object")

    i = match.end()
    n = len(text)
    depth = 1
    expect_key = True
    keys = set()

    while i < n and depth > 0:
        i = _skip_ws_and_comments(text, i, build_js_path)
        if i >= n:
            break
        ch = text[i]
        if ch in ("'", '"', "`"):
            val, next_i = _read_js_string(text, i, build_js_path)
            if depth == 1 and expect_key and ch in ("'", '"'):
                after = _skip_ws_and_comments(text, next_i, build_js_path)
                if after < n and text[after] == ":":
                    keys.add(val)
                    expect_key = False
                    i = after + 1
                    continue
            i = next_i
        elif ch == "{":
            depth += 1
            i += 1
        elif ch == "}":
            depth -= 1
            i += 1
        elif depth == 1 and ch == ",":
            expect_key = True
            i += 1
        elif depth == 1 and expect_key:
            ident_match = JS_IDENT_RE.match(text, i)
            if ident_match:
                after = _skip_ws_and_comments(text, ident_match.end(), build_js_path)
                if after < n and text[after] == ":":
                    keys.add(ident_match.group(0))
                    expect_key = False
                    i = after + 1
                    continue
                i = ident_match.end()
            else:
                i += 1
        else:
            i += 1

    if depth != 0:
        raise DataError(f"{build_js_path}: unclosed `SOURCE_COLLECTIONS` object")
    if not keys:
        raise DataError(f"{build_js_path}: `SOURCE_COLLECTIONS` has no keys")
    return keys


def strip_guillemets(name):
    """Match `site/build.js` display normalization."""
    return name.replace("«", "").replace("»", "")


def has_balanced_guillemets(name):
    """Return True iff `«` and `»` are balanced and never drop below depth 0."""
    depth = 0
    for ch in name:
        if ch == "«":
            depth += 1
        elif ch == "»":
            depth -= 1
            if depth < 0:
                return False
    return depth == 0


def is_valid_module_parts(module, parts):
    """Return True iff `module` is a safe `FormalConjectures.<Collection>...` name."""
    if not has_balanced_guillemets(module):
        return False
    if len(parts) < 2 or parts[0] != "FormalConjectures":
        return False
    for seg in parts:
        if (
            not seg
            or seg != seg.strip()
            or _has_control_chars(seg)
            or seg in (".", "..")
            or "/" in seg
            or "\\" in seg
        ):
            return False
    return True


def is_valid_http_url(value):
    """Return True iff `value` is a valid http/https URL with host and optional valid port."""
    if not isinstance(value, str) or not value:
        return False
    if any(ch.isspace() for ch in value) or _has_control_chars(value):
        return False
    try:
        parsed = urllib.parse.urlparse(value)
    except ValueError:
        return False
    if parsed.scheme not in ("http", "https"):
        return False
    if "\\" in parsed.netloc:
        return False
    hostname = parsed.hostname
    if not hostname or not hostname.strip("."):
        return False
    try:
        port = parsed.port
    except ValueError:
        return False
    if port is not None and not (1 <= port <= 65535):
        return False
    return True


def validate_problems(problems, source, repo_root=None):
    """Validate `problems` and return `(blocking_findings, advisory_collections)`.

    Each blocking finding is a `(code, module, theorem, detail)` tuple.
    `advisory_collections` maps unlisted collection names to conjecture counts.
    """
    root = pathlib.Path(repo_root) if repo_root is not None else None
    fc_root = None
    site_collections = None
    if root is not None:
        if not root.is_dir():
            raise DataError(f"repository root is not a directory: {root}")
        fc_root = (root / "FormalConjectures").resolve()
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
            if not isinstance(value, str) or not value.strip() or _has_control_chars(value):
                raise DataError(
                    f"{source}: entry {index} has a `{field}` that is not a non-empty str "
                    "without control characters"
                )
        for field in LIST_FIELDS:
            if field not in problem:
                raise DataError(f"{source}: entry {index} has no `{field}`")
            if not isinstance(problem[field], list):
                raise DataError(
                    f"{source}: entry {index} has a `{field}` that is not a list"
                )
        for subj_index, subj in enumerate(problem["subjects"]):
            if not isinstance(subj, str) or not subj.strip() or _has_control_chars(subj):
                raise DataError(
                    f"{source}: entry {index} has `subjects[{subj_index}]` that is not a "
                    "non-empty str without control characters"
                )
        for field in BOOL_FIELDS:
            if field not in problem:
                raise DataError(f"{source}: entry {index} has no `{field}`")
            if not isinstance(problem[field], bool):
                raise DataError(
                    f"{source}: entry {index} has a `{field}` that is not a bool"
                )

        if "formalProofs" in problem:
            formal_proofs = problem["formalProofs"]
            if not isinstance(formal_proofs, list):
                raise DataError(
                    f"{source}: entry {index} has a `formalProofs` that is not a list"
                )
        else:
            formal_proofs = []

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

        # 3. Module prefix, safety, collection, and source file checks.
        parts = split_module(module)
        if not is_valid_module_parts(module, parts):
            blocking.append((
                "invalid_module_prefix",
                module,
                theorem,
                f"{theorem} has invalid module name `{module}`",
            ))
        elif root is not None:
            collection = parts[1]
            collection_dir = (root / "FormalConjectures" / collection).resolve()
            if not collection_dir.is_relative_to(fc_root) or not collection_dir.is_dir():
                blocking.append((
                    "missing_collection_dir",
                    module,
                    theorem,
                    f"{theorem} references missing collection directory "
                    f"`FormalConjectures/{collection}`",
                ))
            elif site_collections is not None and collection not in site_collections:
                unlisted_counts[collection] += 1

            rel_path = module_to_path(module)
            source_path = (root / rel_path).resolve()
            if not source_path.is_relative_to(fc_root):
                blocking.append((
                    "invalid_module_prefix",
                    module,
                    theorem,
                    f"{theorem} resolves outside `FormalConjectures/` (`{module}`)",
                ))
            elif not source_path.is_file():
                blocking.append((
                    "missing_source_file",
                    module,
                    theorem,
                    f"{theorem} references missing file `{rel_path}`",
                ))

        # 4. `formalProofs` schema, kind, URL, & conditions validation.
        for fp_index, fp in enumerate(formal_proofs):
            if not isinstance(fp, dict):
                blocking.append((
                    "invalid_formal_proof",
                    module,
                    theorem,
                    f"{theorem}: formalProofs[{fp_index}] is not an object",
                ))
                continue
            kind = fp.get("kind")
            if not isinstance(kind, str) or kind not in VALID_FORMAL_PROOF_KINDS:
                blocking.append((
                    "invalid_formal_proof",
                    module,
                    theorem,
                    f"{theorem}: formalProofs[{fp_index}] has invalid `kind` {kind!r}",
                ))
            link = fp.get("link")
            if not is_valid_http_url(link):
                blocking.append((
                    "invalid_formal_proof",
                    module,
                    theorem,
                    f"{theorem}: formalProofs[{fp_index}] has invalid `link` {link!r}",
                ))
            if "conditions" in fp:
                conds = fp["conditions"]
                if not isinstance(conds, list) or any(
                    not isinstance(c, str) or not c.strip() or _has_control_chars(c)
                    for c in conds
                ):
                    blocking.append((
                        "invalid_formal_proof",
                        module,
                        theorem,
                        f"{theorem}: formalProofs[{fp_index}] has invalid `conditions`",
                    ))

    return blocking, dict(sorted(unlisted_counts.items()))


def load_and_validate(path, repo_root=None):
    """Read `extract_names` JSON at `path` and validate metadata invariants."""
    try:
        text = pathlib.Path(path).read_text(encoding="utf-8")
    except (OSError, UnicodeDecodeError) as error:
        raise DataError(f"cannot read {path}: {error}")
    try:
        raw = json.loads(text, parse_constant=_reject_json_constant)
    except (json.JSONDecodeError, ValueError) as error:
        raise DataError(f"{path} is not valid JSON: {error}")
    if not isinstance(raw, dict):
        raise DataError(f"{path} is not a JSON object")
    problems = raw.get("problems")
    if not isinstance(problems, list):
        raise DataError(f"{path} has no `problems` list")
    blocking, unlisted = validate_problems(problems, path, repo_root=repo_root)
    return len(problems), blocking, unlisted


def annotate(level, code, module, detail):
    """Emit an escaped GitHub Actions workflow annotation attached to `module`'s file."""
    file_prop = _escape_annotation_property(module_to_path(module))
    title_prop = _escape_annotation_property(code)
    message = _escape_annotation_data(detail)
    print(f"::{level} file={file_prop},title={title_prop}::{message}")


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
        print(f"::error::{_escape_annotation_data(error)}")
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
