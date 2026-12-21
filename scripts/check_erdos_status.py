#!/usr/bin/env python3
"""Check if Erdos problem statuses in this repo match erdosproblems.com.

Downloads the latest problems.yaml from teorth/erdosproblems and compares
each problem's status against the @[category research open/solved] annotation
on the main theorem in the corresponding .lean file.

The upstream side is read from the `informal_status` and `formal_status` fields, not from the
`status` string that joins them.

Usage:
  python check_erdos_status.py               # Print mismatches as JSON
  python check_erdos_status.py --create-issues  # Also create GitHub issues
"""

import json
import os
import re
import subprocess
import sys
import urllib.request

YAML_URL = (
    "https://raw.githubusercontent.com/teorth/erdosproblems/main/data/problems.yaml"
)
ERDOS_DIR = os.path.join(
    os.path.dirname(os.path.dirname(os.path.abspath(__file__))),
    "FormalConjectures",
    "ErdosProblems",
)

# A `@[category research ...]` attribute block, read up to its matching `]`. The block may wrap
# over several lines, which is what a `formal_proof` link does, and it may hold other attributes.
CATEGORY_ATTRIBUTE = re.compile(r"\bcategory\s+research\s+(open|solved)\b")

# The declaration an attribute block annotates. `lemma` is as acceptable as `theorem`.
# Some files spell the name `erdosN` without the underscore (`erdos124`, `erdos170`), which is
# the name a Lean file may still declare, so both spellings are read.
ERDOS_DECLARATION = re.compile(r"(?:theorem|lemma)\s+erdos_?(\d+)([\w.'«»]*)")

# Matches the formal_proof attribute (may appear on the same line as category or separate).
# Captures the proof kind.
FORMAL_PROOF_ATTR = re.compile(
    r"formal_proof using (formal_conjectures|lean4|other_system) at",
    re.MULTILINE,
)

# `informal_status.state` is the mathematical status, and these two sets are the whole of its
# vocabulary. `formal_status.state` separately says whether a machine-checked proof exists.
# Upstream also publishes the two joined into `status.state` ("proved (Lean)"), but that is a
# product of two vocabularies and gains a value whenever either side does, so the code reads
# the two fields instead of their combinations.
#
# The split below follows the definitions in the upstream CONTRIBUTING.md. Three of these
# states name a problem that is still open: "decidable" is "both falsifiable and verifiable,
# but not yet solved", and "not provable" and "not disprovable" are each "open in general",
# with a model of set theory that settles the problem one way. "independent" is a resolution,
# so it counts as solved.
OPEN_STATES = {
    "open",
    "falsifiable",
    "verifiable",
    "decidable",
    "not provable",
    "not disprovable",
}
SOLVED_STATES = {"solved", "proved", "disproved", "independent"}

# Upstream states this value explicitly and never leaves it blank, and every other value
# names a proof assistant. CONTRIBUTING.md reserves the right to add assistants, and 6
# problems already carry an undocumented "formalized", so the code tests this one value
# rather than a list that would skip a problem whenever upstream adds a name.
UNFORMALIZED_STATE = "unformalized"


def fetch_yaml():
    # Imported here rather than at the top so the module can be imported without pyyaml,
    # which the tests do and the script-test CI job does not install.
    import yaml

    with urllib.request.urlopen(YAML_URL) as resp:
        return yaml.safe_load(resp.read())


def problem_status(problem):
    """The (informal, formal) status states of a YAML problem.

    Each default claims the least. An absent, null or empty formal state records no
    formalisation, so a settled problem degrades to 'solved' and the code does not invent
    a proof. An absent informal state is not a status at all, so it falls into the
    warn-and-skip path below and does not assert that the problem is open.
    """
    informal = (problem.get("informal_status") or {}).get("state")
    formal = (problem.get("formal_status") or {}).get("state") or UNFORMALIZED_STATE
    return informal, formal


def yaml_status_to_category(informal_state, formal_state):
    """Map a problem's YAML status states to 'open', 'solved', 'formally solved', or None.

    A problem is 'formally solved' when it is settled and upstream records a formalisation.
    An open problem stays open even when a Lean statement of it exists, which is how
    `scan_lean_files` reads this repository: it upgrades a problem to 'formally solved' only
    when the category is already 'solved'.

    Returns None for an informal state this script does not know, which means "we cannot read
    this problem", not "this problem agrees with us".
    """
    if informal_state in OPEN_STATES:
        return "open"
    if informal_state in SOLVED_STATES:
        if formal_state != UNFORMALIZED_STATE:
            return "formally solved"
        return "solved"
    print(
        f"WARNING: unrecognized YAML informal status state: {informal_state!r}",
        file=sys.stderr,
    )
    return None  # unrecognized — skip comparison


def lean_category(cat):
    """Normalize a captured category string to 'open' or 'solved'."""
    if cat == "open":
        return "open"
    return "solved"


def is_variant(suffix):
    """Check if a theorem name suffix indicates a variant (not a main part)."""
    return ".variants." in suffix


def skip_string(source, pos):
    """The position after the string literal that starts at `pos`, which is a double quote."""
    pos += 1
    while pos < len(source):
        if source[pos] == "\\":
            pos += 2
        elif source[pos] == '"':
            return pos + 1
        else:
            pos += 1
    return len(source)


def skip_block_comment(source, pos):
    """The position after the `/- -/` comment that starts at `pos`. Lean comments nest."""
    depth = 1
    pos += 2
    while pos < len(source) and depth:
        if source.startswith("/-", pos):
            depth += 1
            pos += 2
        elif source.startswith("-/", pos):
            depth -= 1
            pos += 2
        else:
            pos += 1
    return pos


def skip_trivia(source, pos):
    """The position of the first token after `pos` that is neither whitespace nor a comment."""
    while pos < len(source):
        if source[pos].isspace():
            pos += 1
        elif source.startswith("--", pos):
            newline = source.find("\n", pos)
            pos = len(source) if newline < 0 else newline + 1
        elif source.startswith("/-", pos):
            pos = skip_block_comment(source, pos)
        else:
            break
    return pos


def strip_comments(text):
    """`text` with every comment replaced by a space. Strings are kept as they are."""
    out = []
    pos = 0
    while pos < len(text):
        if text.startswith("--", pos):
            newline = text.find("\n", pos)
            pos = len(text) if newline < 0 else newline
            out.append(" ")
        elif text.startswith("/-", pos):
            pos = skip_block_comment(text, pos)
            out.append(" ")
        elif text[pos] == '"':
            end = skip_string(text, pos)
            out.append(text[pos:end])
            pos = end
        else:
            out.append(text[pos])
            pos += 1
    return "".join(out)


def attribute_end(source, pos):
    """The position of the `]` that closes the `@[...]` block starting at `pos`, or -1.

    A comment inside the block is skipped, so a `]` in it is not the closing bracket."""
    depth = 0
    while pos < len(source):
        if source.startswith("/-", pos):
            pos = skip_block_comment(source, pos)
            continue
        if source.startswith("--", pos):
            newline = source.find("\n", pos)
            pos = len(source) if newline < 0 else newline + 1
            continue
        char = source[pos]
        if char == '"':
            pos = skip_string(source, pos)
            continue
        if char == "[":
            depth += 1
        elif char == "]":
            depth -= 1
            if depth == 0:
                return pos
        pos += 1
    return -1


def categorised_declarations(source):
    """The `@[category research ...]` declarations in a Lean file.

    Each is a `(category, number, suffix)` triple.

    The attribute block and the declaration need not be adjacent on one line. A `formal_proof`
    link wraps the block over several lines, a `-- TODO` may follow it, and a problem may be
    stated as a `lemma`, so a single-line pattern read 750 of the 1105 problem files and left
    the rest invisible to the status check, including Erdős 1 and 58 (multi-line attributes),
    228 (trailing comment) and 124 (`lemma`).
    """
    found = []
    pos = 0
    while pos < len(source):
        if source.startswith("--", pos):
            newline = source.find("\n", pos)
            pos = len(source) if newline < 0 else newline + 1
        elif source.startswith("/-", pos):
            # Docstrings and ordinary comments cannot annotate anything, and prose about the
            # attribute (a docstring explaining a category, say) must not be read as one.
            pos = skip_block_comment(source, pos)
        elif source[pos] == '"':
            pos = skip_string(source, pos)
        elif source.startswith("@[", pos):
            end = attribute_end(source, pos)
            if end < 0:
                break
            category = CATEGORY_ATTRIBUTE.search(strip_comments(source[pos:end]))
            if category:
                # Several attribute blocks may precede one declaration.
                start = skip_trivia(source, end + 1)
                while source.startswith("@[", start):
                    next_end = attribute_end(source, start)
                    if next_end < 0:
                        break
                    start = skip_trivia(source, next_end + 1)
                declaration = ERDOS_DECLARATION.match(source, start)
                if declaration:
                    found.append((category.group(1), declaration.group(1),
                                  declaration.group(2)))
            pos = end + 1
        else:
            pos += 1
    return found


def scan_lean_files():
    """Return dict mapping problem number (str) -> 'open', 'solved', or 'formally solved'.

    For multi-part problems (no single `erdos_{N}` theorem), collects all
    non-variant theorems. The problem is 'open' if any part is open,
    'formally solved' if all parts are formally solved, and 'solved' otherwise.

    A problem is 'formally solved' if its category is 'solved' and it has a
    @[formal_proof ...] attribute.
    """
    result = {}
    for fname in os.listdir(ERDOS_DIR):
        if not fname.endswith(".lean"):
            continue
        file_number = fname.removesuffix(".lean")
        if not file_number.isdigit():
            continue
        filepath = os.path.join(ERDOS_DIR, fname)
        with open(filepath) as f:
            content = f.read()

        # Check if file has any formal_proof attribute
        has_formal_proof = bool(FORMAL_PROOF_ATTR.search(content))

        # Collect all non-variant theorem categories for this problem number
        main_categories = []
        has_exact_main = False
        exact_main_cat = None
        for cat, number, suffix in categorised_declarations(content):
            if number != file_number:
                continue
            cat = lean_category(cat)
            # Upgrade to 'formally solved' if formal_proof attribute is present
            if cat == "solved" and has_formal_proof:
                cat = "formally solved"
            if suffix == "":
                # Exact match: `erdos_{N}` with no suffix
                has_exact_main = True
                exact_main_cat = cat
            elif not is_variant(suffix):
                main_categories.append(cat)

        if has_exact_main:
            # Single main theorem exists — use its category directly
            result[file_number] = exact_main_cat
        elif main_categories:
            # Multi-part problem: open if any part is open
            if "open" in main_categories:
                result[file_number] = "open"
            elif all(c == "formally solved" for c in main_categories):
                result[file_number] = "formally solved"
            else:
                result[file_number] = "solved"

    return result


def classifiable():
    """Problems the YAML gives a status this script understands.

    A problem missing from this set is not agreeing with us, it is one we cannot read, which
    is a different thing and must not be treated as resolved.
    """
    return {
        str(p["number"])
        for p in fetch_yaml()
        if yaml_status_to_category(*problem_status(p)) is not None
    }


def find_mismatches():
    problems = fetch_yaml()
    yaml_statuses = {}
    for p in problems:
        num = str(p["number"])
        cat = yaml_status_to_category(*problem_status(p))
        if cat is not None:
            yaml_statuses[num] = cat

    lean_statuses = scan_lean_files()

    mismatches = []
    for num, lean_cat in sorted(lean_statuses.items(), key=lambda x: int(x[0])):
        yaml_cat = yaml_statuses.get(num)
        if yaml_cat is None:
            continue  # problem not in YAML or has unrecognized status, skip
        if lean_cat != yaml_cat:
            mismatches.append(
                {
                    "number": num,
                    "lean_status": lean_cat,
                    "yaml_status": yaml_cat,
                }
            )
    return mismatches


def create_issues(mismatches):
    """Create GitHub issues for mismatches, skipping duplicates.

    Requires the `gh` CLI to be installed and GH_TOKEN to be set.
    """
    for m in mismatches:
        num = m["number"]
        title_prefix = f"Erdős Problem {num}: status mismatch"
        title = (
            f"{title_prefix} "
            f"(repo={m['lean_status']}, erdosproblems.com={m['yaml_status']})"
        )

        # Skip if an open issue with this prefix already exists
        result = subprocess.run(
            [
                "gh", "issue", "list",
                "--search", f"{title_prefix} in:title",
                "--state", "open",
                "--json", "number",
            ],
            capture_output=True,
            text=True,
        )
        if result.returncode != 0:
            print(
                f"Failed to check existing issues for Erdős Problem {num} "
                f"(gh exit code {result.returncode}), skipping to avoid "
                f"duplicates",
                file=sys.stderr,
            )
            continue
        existing = json.loads(result.stdout) if result.stdout.strip() else []
        if existing:
            print(f"Issue already exists for Erdős Problem {num}, skipping")
            continue

        body = (
            f"The status of [Erdős problem {num}]"
            f"(https://www.erdosproblems.com/{num}) "
            f"appears to have changed.\n\n"
            f"- **[This repo](http://github.com/google-deepmind/formal-conjectures/blob/main/FormalConjectures/ErdosProblems/{num}.lean)**: `{m['lean_status']}` "
            f"(in `FormalConjectures/ErdosProblems/{num}.lean`)\n"
            f"- **[erdosproblems.com/{num}](https://www.erdosproblems.com/{num})**: `{m['yaml_status']}`\n\n"
            f"Please verify and update the `@[category research ...]` "
            f"annotation if appropriate."
        )
        labels = ["erdos-status-sync"]
        if m["yaml_status"] == "formally solved":
            labels.append("formalisation exists elsewhere")
        cmd = ["gh", "issue", "create", "--title", title, "--body", body]
        for label in labels:
            cmd.extend(["--label", label])
        subprocess.run(cmd)


ISSUE_TITLE_RE = re.compile(r"Erdős Problem (\d+): status mismatch")


def issues_to_close(issues, still_open, known):
    """Which open sync issues no longer describe a real mismatch.

    Kept separate from the `gh` calls so it can be tested.
    """
    out = []
    for issue in issues:
        match = ISSUE_TITLE_RE.match(issue["title"])
        if not match:
            continue
        num = match.group(1)
        # Still mismatched, or a YAML state we cannot read. Either way, leave it alone:
        # "we cannot tell" is not the same as "resolved".
        if num in still_open or num not in known:
            continue
        out.append(issue["number"])
    return out


def close_resolved_issues(mismatches):
    """Close open sync issues whose mismatch has gone away.

    The script opens an issue when this repository and erdosproblems.com disagree, but
    nothing ever closed them, so the label accumulates issues describing a state that no
    longer holds. `mismatches` is everything still disagreeing, so any other open issue under
    the label has been overtaken by a merge.
    """
    # `find_mismatches` keys problems by string, so compare as strings.
    still_open = {str(m["number"]) for m in mismatches}
    known = classifiable()
    result = subprocess.run(
        [
            "gh", "issue", "list",
            "--label", "erdos-status-sync",
            "--state", "open",
            "--limit", "500",
            "--json", "number,title",
        ],
        capture_output=True,
        text=True,
    )
    if result.returncode != 0:
        print(
            f"Failed to list sync issues (gh exit code {result.returncode}), "
            f"not closing anything",
            file=sys.stderr,
        )
        return
    issues = json.loads(result.stdout) if result.stdout.strip() else []
    for number in issues_to_close(issues, still_open, known):
        subprocess.run([
            "gh", "issue", "close", str(number),
            "--comment",
            "The repository and erdosproblems.com now agree on this problem, so there is "
            "no mismatch left to act on. Closed automatically; reopen if that is wrong.",
        ])


def main():
    mismatches = find_mismatches()
    json.dump(mismatches, sys.stdout, indent=2)
    print()  # trailing newline

    if "--create-issues" in sys.argv:
        if mismatches:
            create_issues(mismatches)
        # Runs even when nothing mismatches, which is exactly when there is most to close.
        close_resolved_issues(mismatches)

    return 1 if mismatches else 0


if __name__ == "__main__":
    sys.exit(main())
