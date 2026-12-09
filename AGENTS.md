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

## Research operating standard (Svyable research branches)

This section applies to the gap hunt and every burner (an isolated research
campaign or agent). Carry it into each new research branch and burner task.
It supplements, never overrides, upstream statement and proof requirements.
Keep the upstream mirror clean. Research notes, speculative arguments, and
failed attempts belong in research artifacts, not upstream Lean files.

**Scan → spec → define → attack → concentrate → certify → reduce.**

1. **Scan.** Read the original problem, its exact Lean statement, known
   results, literature, Mathlib, and neighboring definitions. Record sources,
   existing reductions, and known obstructions. Search for counterexamples
   and degenerate cases before assuming the statement is correct.
2. **Spec (Lamport-style, backwards).** Pin the source-faithful full target,
   quantifiers, hypotheses, and intended conclusion at a specific revision.
   Work backward from the conclusion to a dependency skeleton of exact
   lemma statements. Mark each node known, missing, or blocked. Pin the
   resulting gap list and acceptance criteria before attempting proofs.
   A reduction target must include the exact original problem, the exact
   destination statement, and the direction of implication required.
   Do not silently weaken or replace a target; record and justify any
   specification revision and revalidate its dependencies.
3. **Define (Alpöge-style).** Search for existing mathematical structures
   and APIs that express the skeleton. When the right definition does not
   exist, construct it, checking non-vacuity, boundary cases, equivalences
   and compatibility with existing definitions. Recompute the skeleton
   after a definition changes. Do not introduce a definition that merely
   renames the desired conclusion or assumes the missing result.
4. **Attack (propose–verify–repair).** Explore proof routes, reductions,
   counterexamples, and computational experiments against the pinned spec.
   Give each burner an exact target and isolated branch or worktree.
   Preserve failed attempts and useful intermediate results with their
   dependencies, commands, revisions, and observed errors. Treat numerical
   evidence as evidence, not as a proof of an unrestricted theorem.
5. **Concentrate.** Rank the frontier best-first by leverage: which single
   missing lemma would unlock the largest portion of the full dependency
   skeleton or eliminate the most consequential obstruction? Prefer a
   decisive lemma to many easy peripheral lemmas. Break ties by tractability,
   dependency cost, and the value of falsification. Re-rank when evidence
   changes; stop or redirect burners pursuing dominated routes.
6. **Certify (truth-first).** Lean's kernel is the arbiter of formal proof.
   Build the changed scope with the pinned toolchain and warning policy,
   inspect the exact theorem and transitive axioms (e.g. `#print axioms`),
   and reject new axioms, `sorryAx`, hidden assumptions, or changed goals as
   substitutes for proof. Respect repository-approved foundational axioms
   and proof policy. Capture commands, outputs, toolchain and commit
   revisions, theorem names, and verification traces as review artifacts.
   For computational certificates, retain reproducible inputs, exact
   verifier code, bounds and outputs, and distinguish externally verified
   computation from kernel certification. If the required build or
   verification cannot run, label the artifact unverified; do not claim
   certification, a solved problem, or a completed formal proof.
7. **Reduce.** Ship a full certified solution when available. Otherwise
   ship a certified reduction A to B as a first-class deliverable: state
   and prove B implies A (or the appropriate equivalence), list every
   residual assumption, identify whether B is known or open, and queue
   the remaining exact B target when unresolved. If B is known, cite and
   connect its proof; do not call A solved until the composition is
   certified. Repeat the pipeline on B. If neither a full solution nor
   a certified reduction is available, record progress and blockers
   without presenting them as shipped results.

Each target ledger records the source and pinned revision, specification,
dependency skeleton, definitions, ranked gaps, burner ownership, proof and
counterexample attempts, certification status, and remaining reductions.
Claim work before duplicating it; share verified lemmas and negative results
across burners. Keep conjectural, computationally checked, Lean-candidate,
and kernel-certified statuses distinct. A trace is evidence of a check,
not a replacement for it.

Before upstream submission, follow the existing repository contribution
and proof rules, including Palomar registration where required. Publish
only claims supported by the actual checked artifact and its scope.

## Svyable submission gate: full unconditional treatments

This is the publication standard for Svyable research campaigns and all burners,
not a change to upstream contribution scope. Research progress and submission
readiness are separate. Do not submit a conditional result, reduction, fragment,
scaffold, or weakened substitute for the intended problem to Palomar or represent
it as a completed result in public correspondence.

- Default to the full source-faithful main statement. A separately named variant
  may be a submission target only when explicitly authorized as such; prove its
  entire exact statement unconditionally and disclose the remaining parent scope.
- Discharge every mathematical premise beyond the intrinsic hypotheses of the
  pinned statement in the same auditable Lean dependency closure. Do not replace
  an unresolved premise by a custom axiom, typeclass, oracle, vacuous definition,
  or a theorem proved in a disconnected toolchain. A published theorem used as
  an input must itself have a connected, certified Lean proof.
- Require a proof-only build, exact statement and definition comparison, a
  transitive axiom audit (standard foundational axioms only: `propext`,
  `Classical.choice`, `Quot.sound`), zero reachable admissions, and independent
  kernel replay at the same immutable submission revision. Run registry-specific
  mechanical preflight when available. Do not infer success from green checks
  for unrelated lemmas or an earlier revision.
- Audit original source fidelity, non-vacuity, mathematical scope, prior art,
  attribution, licensing, and submission authorization. Distinguish classical
  formalization from new mathematics; do not assert priority without evidence.
- Maintain an exact gap ledger for blocked targets. Pursue the missing lemma
  with greatest leverage on the full unconditional theorem. Keep certified
  reductions and conditional variants in the research queue; compose and replay
  the complete proof once their premises are discharged.
- Require explicit user approval for the external submission itself. Never
  describe a candidate as registered without a registry record.
