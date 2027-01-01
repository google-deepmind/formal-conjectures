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

# Matches one or more @[...] attribute blocks (possibly multiline) immediately
# before an erdos theorem/lemma declaration, after comments are stripped.
# Note: 'formally solved' is no longer a valid category value.
ATTR_THEN_DECL = re.compile(
    r'((?:@\[(?:"[^"\\]*(?:\\.[^"\\]*)*"|[^\]"])*\]\s+)+)'
    r"(?:(?:private|protected|noncomputable)\s+)*"
    r"(?:theorem|lemma)\s+erdos_?(\d+)([\w.']*)(?=[\s:(])",
    re.MULTILINE,
)

# Matches a single @[...] attribute block (allowing multiline content and strings).
ATTR_BLOCK = re.compile(r'@\[((?:"[^"\\]*(?:\\.[^"\\]*)*"|[^\]"])*)\]')

# Strips quoted strings before scanning attribute entries.
QUOTED_STRING = re.compile(r'"[^"\\]*(?:\\.[^"\\]*)*"', re.DOTALL)

# Matches an actual `category research (open|solved)` attribute entry.
RESEARCH_CATEGORY = re.compile(r"\s*category\s+research\s+(open|solved)\s*")

# Matches the formal_proof attribute (may appear on the same line as category or separate).
# Captures the proof kind.
FORMAL_PROOF_ATTR = re.compile(
    r"formal_proof using (formal_conjectures|lean4|other_system) at",
    re.MULTILINE,
)

# Matches the start of a top-level declaration, after comments are stripped.
# Captures its attributes and its name, which is empty for an anonymous instance.
DECLARATION = re.compile(
    r'^((?:@\[(?:"[^"\\]*(?:\\.[^"\\]*)*"|[^\]"])*\]\s+)*)'
    r"(?:(?:public|private|protected|noncomputable|unsafe|partial|local|scoped)\s+)*"
    r"(?:theorem|lemma|def|abbrev|instance|opaque|axiom|structure|class|inductive)\b"
    r"[ \t]*([\w.']*)",
    re.MULTILINE,
)

# Matches the start of a top-level command, which ends the declaration before it.
COMMAND = re.compile(
    r"^(?:@\[|(?:public|private|protected|noncomputable|unsafe|partial|local|scoped|theorem"
    r"|lemma|def|abbrev|instance|opaque|axiom|structure|class|inductive|example|namespace"
    r"|section|end|open|variable|universe|set_option|attribute|notation)\b)",
    re.MULTILINE,
)

# A declaration that contains one of these has no complete proof in the file.
INCOMPLETE_PROOF = re.compile(r"\b(?:sorry|admit|sorryAx)\b")

# Matches an import of another problem file, whose theorems may be unproved.
PROBLEM_IMPORT = re.compile(r"^(?:public\s+)?import\s+FormalConjectures\.", re.MULTILINE)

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


def strip_lean_comments(content):
    """Replace Lean line and block comments with whitespace while preserving strings."""
    out = []
    i = 0
    n = len(content)
    while i < n:
        if content[i] == '"':
            j = i + 1
            while j < n:
                if content[j] == "\\":
                    j += 2
                elif content[j] == '"':
                    j += 1
                    break
                else:
                    j += 1
            out.append(content[i:j])
            i = j
        elif content.startswith("--", i):
            j = content.find("\n", i + 2)
            out.append(" ")
            if j == -1:
                break
            out.append("\n")
            i = j + 1
        elif content.startswith("/-", i):
            depth = 1
            i += 2
            has_newline = False
            while i < n and depth > 0:
                if content.startswith("/-", i):
                    depth += 1
                    i += 2
                elif content.startswith("-/", i):
                    depth -= 1
                    i += 2
                else:
                    if content[i] == "\n":
                        has_newline = True
                    i += 1
            out.append("\n" if has_newline else " ")
        else:
            out.append(content[i])
            i += 1
    return "".join(out)


def extract_research_category(attr_header):
    """Extract 'open' or 'solved' from actual @[...] entries in an attribute header."""
    for block in ATTR_BLOCK.finditer(attr_header):
        cleaned = QUOTED_STRING.sub("", block.group(1))
        for entry in cleaned.split(","):
            cat_match = RESEARCH_CATEGORY.fullmatch(entry)
            if cat_match:
                return lean_category(cat_match.group(1))
    return None


def formally_proved_declarations(stripped):
    """Names of the declarations in a comment-stripped file that have a formal proof.

    A declaration has a formal proof if its own attributes include `formal_proof`, or if it
    is proved inline. An inline proof must be complete: it has no `sorry`, and it does not
    mention a declaration in the same file that lacks a formal proof.

    This reads text and does not run Lean, so it prefers to miss an inline proof than to
    invent one. In a file that imports another problem file, only links count, because the
    imported theorems may be unproved.
    """
    links_only = PROBLEM_IMPORT.search(stripped)
    proved = set()
    unproved = []
    inline = {}  # name -> text of the declaration, for candidate inline proofs
    for m in DECLARATION.finditer(stripped):
        name = m.group(2)
        end = COMMAND.search(stripped, m.end())
        body = stripped[m.end():end.start() if end else len(stripped)]
        if FORMAL_PROOF_ATTR.search(m.group(1)):
            proved.add(name)
        elif links_only or INCOMPLETE_PROOF.search(body):
            unproved.append(name)
        else:
            inline[name] = inline.get(name, "") + body

    # An inline proof that uses an unproved declaration is itself unproved.
    while unproved:
        name = unproved.pop()
        inline.pop(name, None)
        if not name:
            continue
        mention = re.compile(rf"(?<![\w']){re.escape(name)}(?![\w'])")
        for user in [u for u, body in inline.items() if mention.search(body)]:
            del inline[user]
            unproved.append(user)
    return proved | inline.keys()


def scan_lean_content(content, file_number):
    """Classify a single Lean file's problem content as 'open', 'solved', 'formally solved', or None.

    For multi-part problems (no single `erdos_{N}` theorem), collects all
    non-variant declarations. The problem is 'open' if any part is open,
    'formally solved' if all parts are formally solved, and 'solved' otherwise.

    A theorem is 'formally solved' if its category is 'solved' and it has its own formal
    proof, either linked or inline (see `formally_proved_declarations`). A proof of another
    theorem in the file, such as a variant, does not count.
    """
    stripped = strip_lean_comments(content)
    formally_proved = formally_proved_declarations(stripped)

    main_categories = []
    has_exact_main = False
    exact_main_cat = None
    for m in ATTR_THEN_DECL.finditer(stripped):
        if m.group(2) != file_number:
            continue
        cat = extract_research_category(m.group(1))
        if cat is None:
            continue
        suffix = m.group(3)  # e.g. "", "_cycles", ".parts.i", ".variants.foo"
        name = m.group(0).split()[-1]  # the match ends with the declaration name
        if cat == "solved" and name in formally_proved:
            cat = "formally solved"
        if suffix == "":
            # Exact match: `erdos_{N}` or `erdos{N}` with no suffix
            has_exact_main = True
            exact_main_cat = cat
        elif not is_variant(suffix):
            main_categories.append(cat)

    if has_exact_main:
        return exact_main_cat
    if main_categories:
        if "open" in main_categories:
            return "open"
        if all(c == "formally solved" for c in main_categories):
            return "formally solved"
        return "solved"
    return None


def scan_lean_files():
    """Return dict mapping problem number (str) -> 'open', 'solved', or 'formally solved'.

    Scans numeric `.lean` files in `ERDOS_DIR` via `scan_lean_content`.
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

        status = scan_lean_content(content, file_number)
        if status is not None:
            result[file_number] = status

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
