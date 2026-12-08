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

Do not disable the Palomar entry linter (`linter.style.formal_proof_palomar`). For a
`research solved` problem, link `formal_proof` to a [Palomar](https://palomar-registry.org/)
entry. If no entry exists, create one first, then link to it.

## Start with existing code

Follow the style of an existing file. Start by copying one from the same directory.

Search Mathlib, `FormalConjecturesForMathlib/`, and nearby problem files before you add a
definition, API, or notation. Search names and documentation with `rg`. Use `#check` to confirm
the type of a candidate declaration.

Put each problem in `FormalConjectures/<Source>/`. Keep closely related variants in the same
file. Put reusable mathematics in `FormalConjecturesForMathlib/`. That directory must not
contain `sorry`.

`FormalConjecturesTest/` tests only the repository tooling in `FormalConjecturesUtil/`. Do not
add tests for `FormalConjecturesForMathlib/` there. Put lemmas and sanity checks for a shared
definition in the `FormalConjecturesForMathlib/` file that defines it.

Problem files normally import only `FormalConjecturesUtil`.
`FormalConjecturesForMathlib/` files import only the required Mathlib modules.

## Gap hunt and burner operating standard

All gap-hunt targets and burners follow this pipeline:
**scan → spec → define → attack → concentrate → certify → reduce**.
This is a research workflow, not an exception to repository scope or [PROOFS.md](PROOFS.md).
Keep exploratory work and long proofs outside the statement files; use the existing proof
contribution rules for any upstream change.

1. **Scan.** Inventory relevant published results, Mathlib declarations, local definitions,
   and existing formal proofs. Confirm candidate types with `#check`. Separate known
   mathematics, missing formal infrastructure, and genuinely open mathematical gaps.
2. **Spec (Lamport, spec-first).** Work backwards from the exact full target theorem or an
   exact reduction. Pin the Lean statement, assumptions, quantifiers, boundary cases, and
   backwards proof skeleton. Enumerate the missing lemmas and dependencies as the gap list.
   Do not start proof work until the specification is exact. Revalidate the skeleton when
   definitions or assumptions change; never silently weaken the target.
3. **Define (Alpöge, definition-first).** Look for the right existing abstraction before
   introducing one. If a missing definition or interface exposes the mathematical
   structure, build it first. Verify that it faithfully models the intended object.
   Follow the existing conventions and keep shared infrastructure kernel-checked.
4. **Attack (ulam.ai, truth-first).** Run a propose–verify–repair loop. Test candidate
   lemmas against Lean and counterexamples, repair failures, and retain reproducible
   traces of attempts and results. Do not infer mathematical truth from plausible prose
   or a successful build containing placeholders.
5. **Concentrate.** Rank the frontier best-first by leverage on the full target, not ease
   of proof. Identify the one lemma most likely to flip the outcome, explain why its
   discharge matters, and focus the next attack on it. Re-rank when evidence changes.
6. **Certify.** Lean is the certification arbiter. Build the changed scope with
   `--wfail`, inspect the target with `#print axioms`, and check the complete dependency
   chain under the intended assumptions. Reject `sorryAx`, unapproved axioms, or
   unreported trust assumptions as evidence of a full solution. Record exact declarations,
   pinned revisions/toolchain, commands, outcomes, and any remaining assumptions as review
   artifacts. Report unrun or failed checks explicitly. Follow [PROOFS.md](PROOFS.md).
7. **Reduce.** A full solution or a certified reduction is a first-class deliverable.
   To reduce target A to B, certify that B implies A (including any necessary translations
   or side conditions). If B is established, discharge it and certify A. If B is open,
   ship the certified conditional implication, explicitly label A unsolved, and queue B
   with its own pinned spec and gap list. Repeat the pipeline for B.

For each target, retain a reproducible record of the source and exact specification, backwards
skeleton and gap list, definitions and existing results, ranked frontier and selected lemma,
verification traces, and final disposition. Distinguish a certified full solution, a certified
reduction with an unresolved premise, a certified supporting lemma, and an uncertified attempt.
Supporting lemmas are useful intermediate work, not solved conjectures. Do not count a fragment,
an unchecked claim, or a conditional result as a full solution.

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
