# Agent guidelines

Formal Conjectures states open mathematical problems in Lean 4. It is a statement
repository, not a proof repository: almost every problem is `sorry`.

**Do not add solved problems from arXiv (`FormalConjectures/Arxiv`), the OEIS
(`FormalConjectures/OEIS`), or MathOverflow (`FormalConjectures/Mathoverflow`). New
additions of solved problems from these sources are out of scope, even if they were settled
recently; add only open problems.** Solved statements belong here only as variants alongside
an open conjecture in the same file, as part of a dedicated problem list, or when updating
an existing `research open` entry after it is solved.

[CONTRIBUTING.md](CONTRIBUTING.md) is the reference for conventions, folders, and attributes.
Also follow any `README.md` in the directory that you change.

Use these detailed guides when the task needs them:

- [PROOFS.md](PROOFS.md) for proofs and `formal_proof` claims
- [STATEMENTS.md](STATEMENTS.md) for adding and reviewing statements

Do not disable the Palomar entry linter (`linter.style.formal_proof_palomar`) for a new link.
For a `research solved` problem with `formal_proof` links, at least one must point to a
[Palomar](https://palomar-registry.org/) entry; a conditional Palomar link does not satisfy
this for an unconditional `formal_proof`. Changing `research open` to `research solved` does
not require a `formal_proof` attribute or a Palomar entry, though a Palomar entry is preferred
when a formal proof is available. Cite the solution in the theorem docstring. If a Palomar
entry is pending, open an issue (or update an existing one) linking to the pending submission.
Wait until the entry is accepted before opening a status-change PR, to avoid redundant PRs. If
adding a `formal_proof` link and no entry exists, submit one first and wait for acceptance.
Existing proofs without a Palomar entry can disable this check for one declaration with
`set_option linter.style.formal_proof_palomar false in` before its docstring. Once a
declaration has a matching Palomar entry link, sibling non-Palomar `formal_proof` links on
the same declaration are accepted without disabling the linter. When a statement already has
a GitHub `formal_proof` link, do not replace it. Add the Palomar `formal_proof` link in
addition, and remove any `set_option linter.style.formal_proof_palomar false in` once a
matching Palomar link makes it redundant.

## Start with existing code

Follow the style of an existing file. Start by copying one from the same directory.

Search Mathlib, `FormalConjecturesForMathlib/`, and nearby problem files before you add a
definition, API, or notation. Search names and documentation with `rg`. Use `#check` to confirm
the type of a candidate declaration.

Put sourced problems in `FormalConjectures/<Source>/`. Keep closely related variants in the same
file. Put reusable mathematics in `FormalConjecturesForMathlib/`. That directory must not
contain `sorry`.

Put user-proposed conjectures in `FormalConjecturesExperimental/`, following the usual statement
conventions.

`FormalConjecturesTest/` tests only the repository tooling in `FormalConjecturesUtil/`. Do not
add tests for `FormalConjecturesForMathlib/` there. Put lemmas and sanity checks for a shared
definition in the `FormalConjecturesForMathlib/` file that defines it.

Problem files normally import only `FormalConjecturesUtil`.
`FormalConjecturesForMathlib/` files import only the required Mathlib modules.

Prefer a simple statement using Mathlib in `FormalConjectures/` when it expresses the
source faithfully. Use `FormalConjecturesFrontier/` when a dependency beyond Mathlib
provides substantial definitions or theory needed for the statement. Follow its
[README](FormalConjecturesFrontier/README.md).

## State the source faithfully

Read the cited source. Make the Lean statement, its docstring, and the source agree. Check the
order and scope of quantifiers, bounds, hypotheses, and all variants. Test empty and smallest
inputs. See [STATEMENTS.md](STATEMENTS.md) for the detailed checks.

State the unknown of a value question as a definition `<theorem>.answer := sorry` before the
theorem, and refer to it by that name in the statement. A tautological value is not a
mathematical solution.
Tag a theorem with `@[question]` when the source asks a yes-or-no question, and with
`@[question value]` when it asks for a value, rather than makes a claim.

## Write clear documentation

Write documentation in simple, concise technical English. Prefer short sentences, common
words, and one instruction or claim per sentence. Remove repetition and details that do not
help a contributor complete the task.

Use the same style for all repository communication. This includes issues, pull requests,
reviews, and comments.

Give each module a docstring with its sources. Give each `research open`, `research solved`,
and `textbook` theorem a concise docstring that states the problem. Explain a non-obvious domain
restriction when it is needed to exclude a degenerate case.

Use LaTeX for mathematics in problem docstrings. Use code formatting for Lean and Mathlib API
names. Do not put review notes or a proposed proof of an open problem in a Lean file.

## AI contributions and disclosure

Contributions with or without AI assistance are welcome and useful to the repository.
Use these PR labels to help reviewers understand who they are communicating with and
choose an appropriate review approach:

- `ai-generated`: AI had substantial input in writing the PR's code.
- `human-checked`: a human has checked the PR after it was opened. A human must add this
  label through GitHub's public web interface. AI agents must not add it.

The labels are independent: a PR can have both.

Start AI-generated GitHub communication with `🤖`. This includes issue bodies, PR
descriptions, comments, and reviews. Do not add this prefix to PR or issue titles.

Name the model when possible. You may omit its name if it is unknown or confidential,
as may be the case for internal models. Put the model name at the end of PR descriptions.
In comments and reviews, put it in italics immediately after the opening emoji,
for example `🤖 *Model: GPT-6.*`.

## Keep the Lean simple

- Follow Mathlib naming conventions.
- Use local notation for notation that is specific to one problem.
- Omit type annotations that Lean can infer.
- Write placeholders as `by sorry`.
- Keep AMS tags in ascending order, such as `AMS 15 51`.
- Do not use a global `open Classical`. Use `open scoped Classical in` or provide a local
  `Decidable` instance.
- Do not add placeholder definitions, incomplete types, unused imports, debug code, or commented
  out code.

## Build the changed scope

Build every module that you change. Do not build the whole project locally for a problem-file
change.

```bash
lake --wfail build 'FormalConjectures.ErdosProblems.«361»'
```

Use the wider target only when the changed scope requires it:

```bash
lake --wfail build FormalConjecturesForMathlib  # shared definitions
lake --wfail test                               # repository utilities
```

`--wfail` turns warnings into failures, as CI does. Fix every warning in the changed scope.

## Write a readable pull request

Keep the pull request description concise and easy to scan. State what changed, why it changed,
and how you checked it. Include only formalisation choices, limitations, or reviewer notes that
affect the change. Remove narration, repetition, and unrelated detail.

Put reviewer notes in the pull request, not in Lean comments. To close several issues, repeat
the keyword: `Fixes #1, fixes #2`.

Before requesting review, check that:

- each changed module builds with `--wfail`
- each problem theorem has one `category` and at least one AMS tag
- module and theorem docstrings follow the source and cite it
- the statement handles its boundary cases
- `FormalConjecturesForMathlib/` contains no `sorry`
- the diff contains only intended files and changes
