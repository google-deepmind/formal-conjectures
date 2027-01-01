# How to contribute

We'd love to accept your patches and contributions to this project. Contributions
of all kinds are welcome, from adding new formalisations to fixing inaccuracies.

## Before you begin

### Sign our Contributor License Agreement

Contributions to this project must be accompanied by a
[Contributor License Agreement](https://cla.developers.google.com/about) (CLA).
You (or your employer) retain the copyright to your contribution; this simply
gives us permission to use and redistribute your contributions as part of the
project.

If you or your current employer have already signed the Google CLA (even if it
was for a different project), you probably don't need to do it again.

Visit <https://cla.developers.google.com/> to see your current agreements or to
sign a new one.

### Review our community guidelines

This project follows
[Google's Open Source Community Guidelines](https://opensource.google/conduct/).

## Ways to contribute

1. **Formalise a problem.** You can find problem lists ready to be worked on in
   our [list of Milestones](https://github.com/google-deepmind/formal-conjectures/milestones).
   You can also filter by the AMS 2020 Classification (e.g.
   [Group Theory Issues](https://github.com/google-deepmind/formal-conjectures/issues?q=is%3Aissue%20state%3Aopen%20label%3A%22ams-20%20Group%20theory%20and%20generalizations%22))
   or take a look at
   [good first issues](https://github.com/google-deepmind/formal-conjectures/issues?q=is%3Aissue%20is%3Aopen%20no%3Aassignee%20label%3A%22good%20first%20issue%22)
   if you are new to Lean. Browse
   [unassigned new conjectures](https://github.com/google-deepmind/formal-conjectures/issues?q=is%3Aissue+is%3Aopen+no%3Aassignee+label%3A%22new+conjecture%22)
   and comment on the issue (e.g., "I plan to work on this") to have it
   assigned to you.

   More generally, we encourage adding formalisations of *open* conjectures from
   all sorts of sources, including:

   - **Literature:** textbooks, problem books and research papers (including
     [arXiv](https://arxiv.org/archive/math)).
   - **Community resources:**
     [Wikipedia](https://en.wikipedia.org/wiki/List_of_unsolved_problems_in_mathematics),
     [MathOverflow](https://mathoverflow.net/) and the
     [OEIS](https://oeis.org/).
   - **Problem lists:** Famous collections
     ([Millennium](https://www.claymath.org/millennium-problems/),
     [Smale](https://en.wikipedia.org/wiki/Smale%27s_problems), Yau),
     [Erdős Problems](https://www.erdosproblems.com/),
     [Ben Green's list](https://people.maths.ox.ac.uk/greenbj/papers/open-problems.pdf),
     [Kourovka notebook](https://arxiv.org/pdf/1401.0300) or
     [The Scottish Book](https://en.wikipedia.org/wiki/Scottish_Book).

   We are also interested in the formalised statements of solved variants of
   open conjectures and solved statements from dedicated problem lists.
   **Apart from that, new additions of solved problems are out of scope, even if
   they were settled recently. In particular, do not add solved problems from
   arXiv (`FormalConjectures/Arxiv`), the OEIS (`FormalConjectures/OEIS`), or
   MathOverflow (`FormalConjectures/Mathoverflow`); add only open problems from
   those sources.**
   While the main goal is to collect conjecture statements, we appreciate
   the inclusion of very short proofs for solved items or counterexamples,
   especially if they are illuminating and testing the definitions.
   **Longer proofs (i.e. more than 25-50 lines) are not to be included in this
   repository.** Instead, we welcome you to host your proof in your own
   repository and link to it using the `formal_proof` mechanism described
   below. For formal proofs of research problems, the `formal_proof` mechanism should always link to
   a [Palomar](https://palomar-registry.org/) entry.
   This does not apply to `FormalConjecturesForMathlib`, where we want
   all statements to have proofs.

3. **Open issues** describing problems you'd like to see formalised. Such an
   issue should contain links to suitable references, and ideally a precise
   informal statement of the conjecture.

4. **Improve referencing and tagging** of existing problems — for example,
   adding pointers to references in already existing files, or adding
   additional relevant `AMS` subject attributes to statements.

5. **Mark a problem as solved.** If you become aware that a problem currently
   tagged `@[category research open]` has been solved, update its tag to
   `@[category research solved]` and cite the solution in its docstring.
   This status change does not require a `formal_proof` attribute or a Palomar
   entry. A Palomar entry is preferred when a formal proof is available;
   the registry requirement applies only to `formal_proof` links, as described
   [below](#the-formal_proof-attribute). Do not use `formal_proof` for an
   informal solution.

   If a Palomar entry for the problem is pending, open an issue (or update an
   existing one) linking to the pending submission. Wait until the entry is
   accepted before opening a status-change PR, to avoid redundant PRs.

6. **Fix misformalisations.** PRs fixing incorrect formal statements and issues
   flagging problems are especially appreciated.

## Contribution process

1. **Sign the [Google CLA](https://cla.developers.google.com/)** (required
   once per contributor).
2. Open a GitHub issue describing your planned contribution (if the issue does
   not already exist).
3. Fork the
   [repository](https://github.com/google-deepmind/formal-conjectures) and
   create a branch.
4. Add your formalised conjecture in the appropriate subdirectory of
   `FormalConjectures/`. Use `FormalConjecturesExperimental/` for your own
   conjectures or `FormalConjecturesFrontier/` for statements that require
   dependencies beyond Mathlib.
5. Definitions and results which are needed to formulate the conjecture should
   be added in a separate file in `FormalConjecturesForMathlib` in the
   appropriate subdirectory.
6. Add this file to the index in `FormalConjecturesForMathlib.lean`.
7. Verify that the embedded links are not broken.
8. Ensure the project builds: `lake build`.
9. Submit a Pull Request and link it to the issue you created.

## Getting started with Lean 4

If you're new to Lean 4, install
[elan, lake, and Lean](https://leanprover-community.github.io/get_started.html),
then:

```bash
git clone https://github.com/google-deepmind/formal-conjectures
cd formal-conjectures
lake exe cache get   # download prebuilt Mathlib oleans
lake build
```

Join the
[Formal Conjectures Zulip channel](https://leanprover.zulipchat.com/#narrow/channel/524981-Formal-conjectures)
for help and discussion.

## Choosing a folder and category

### Folder

Use `FormalConjecturesExperimental/` to propose conjectures you find interesting.
Experimental files may import other experimental modules and follow the same
import rules as core files for all other dependencies.

Each top-level directory under `FormalConjectures/` corresponds to where the
conjecture was sourced from. Place your file in the directory that matches the
source you cite:

- `Arxiv` — open problems from arXiv preprints (**do not add solved problems**; see [`FormalConjectures/Arxiv/README.md`](FormalConjectures/Arxiv/README.md)).
- `Books` — books and textbooks.
- `ErdosProblems` — [erdosproblems.com](https://www.erdosproblems.com/).
- `GreensOpenProblems` — [Ben Green's open-problems list](https://people.maths.ox.ac.uk/greenbj/papers/open-problems.pdf).
- `HilbertProblems` — [Hilbert's problems](https://en.wikipedia.org/wiki/Hilbert%27s_problems).
- `Kourovka` — [Kourovka Notebook](https://arxiv.org/pdf/1401.0300) (group
  theory).
- `Mathoverflow` — open problems from [MathOverflow](https://mathoverflow.net/) (**do not add solved problems**; see [`FormalConjectures/Mathoverflow/README.md`](FormalConjectures/Mathoverflow/README.md)).
- `Millennium` — [Millennium Prize Problems](https://www.claymath.org/millennium-problems/).
- `OEIS` — open problems from the [OEIS](https://oeis.org/) (**do not add solved problems**; see [`FormalConjectures/OEIS/README.md`](FormalConjectures/OEIS/README.md)).
- `OpenQuantumProblems` — open problems in quantum theory.
- `OptimizationConstants` — open problems about optimization constants.
- `Paper` — research papers not on arXiv.
- `Wikipedia` — [Wikipedia's list of unsolved problems](https://en.wikipedia.org/wiki/List_of_unsolved_problems_in_mathematics).
- `WrittenOnTheWallII` — the "Written on the Wall II" problem list.
- `Other` — anything that doesn't fit above.

If your source genuinely doesn't fit any of these, use `Other` or open an
issue to discuss adding a new top-level directory before doing so.

### Category

Pick a category tag based on the statement's current status and purpose:

- The conjecture is **open** (no accepted proof) → `@[category research open]`.
- The conjecture has been **solved** (informally accepted, or formally proved
  here or elsewhere) → `@[category research solved]`.
- It's a **textbook-level** problem included as a special case or building
  block of a research problem → `@[category textbook]`.
- The statement defines basic theory around a definition you introduced →
  `@[category API]`.
- The statement is a unit test for a definition or theorem statement →
  `@[category test]`.

See [The `@[category]` attribute](#the-category-attribute) below for the
detailed semantics of each tag.

## File structure conventions

Every `.lean` file should follow this structure:

```lean
/-
Copyright YYYY The Formal Conjectures Authors.

Licensed under the Apache License, Version 2.0 (the "License");
you may not use this file except in compliance with the License.
You may obtain a copy of the License at

    https://www.apache.org/licenses/LICENSE-2.0

Unless required by applicable law or agreed to in writing, software
distributed under the License is distributed on an "AS IS" BASIS,
WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied.
See the License for the specific language governing permissions and
limitations under the License.
-/
module

public import FormalConjecturesUtil

/-!
# Problem Title
*Reference:* [source](https://…)
-/

@[expose] public section

namespace MyProblem

@[category research open, AMS 11]
theorem my_conjecture : Statement := by
  sorry

end MyProblem
```

Replace `YYYY` with the current year, and consider adding yourself to the list
of authors in the `AUTHORS` file.

Problem files are modules. Without `@[expose] public section`, all declarations
of a module are private.

## The `@[category]` attribute

A tag to mark the category of a problem statement. Every statement must have
exactly one category tag. The allowed categories are:

- `@[category research open]` — an unsolved open mathematical problem or
  conjecture for which no solution or proof is currently accepted by the
  mathematical community.
- `@[category research solved]` — a problem with an established solution. This
  includes problems that have a formal proof within this repository, a formal
  proof of an equivalent statement found elsewhere, or an informal solution
  widely accepted by experts in the field.
- `@[category textbook]` — a math problem at the high school, undergraduate,
  or graduate level. This repository targets research level problems; textbook
  problems should only be contributed if they are directly related to a
  research level problem (e.g. as a special case).
- `@[category API]` — a statement that constructs basic theory around a new
  definition.
- `@[category test]` — a "unit test" statement, useful to check e.g. new
  definitions or theorem statements.

Example:

```lean
@[category research open]
theorem foo : Transcendental ℚ (rexp 1 + π) := by
  sorry

@[category research solved]
theorem bar : FermatLastTheorem := by
  sorry
```

## The `@[formal_proof]` attribute

The `formal_proof` attribute records the existence and location of a formal
proof. This is independent of the `category` attribute and can be used with
any category.

Use `@[formal_proof using <kind> at "link"]` where `<kind>` is one of:

- `formal_conjectures` — formally proved in this repository.
- `lean4` — formally proved in Lean 4 elsewhere (e.g. Mathlib or another
  repository).
- `other_system` — formally proved in another formal system (Rocq, Isabelle,
  etc.).

For a `research solved` problem with `formal_proof` annotations, at least one link must point
to a Palomar entry at `https://palomar-registry.org/entry.html?id=...`. This requirement
applies only to `formal_proof` links; the `research solved` category alone does not require an
entry. If no entry exists, submit one and wait for it to be accepted before adding the link.
The linter checks the URL's shape, not whether the entry exists. Violations are errors. This
also applies to conditional formal proofs, and a conditional Palomar link does not satisfy it
for an unconditional `formal_proof`. Once a declaration has a matching Palomar entry link,
sibling non-Palomar `formal_proof` links on the same declaration are accepted without disabling
the linter. Do not disable this check for a new link. Existing proofs without a Palomar entry
can disable this check for one declaration with
`set_option linter.style.formal_proof_palomar false in` before its docstring. The other
formal proof checks remain enabled.

Do not replace an existing GitHub `formal_proof` link with a Palomar link. Add the Palomar
`formal_proof` attribute in addition to it. Once a matching Palomar link makes it redundant,
remove any `set_option linter.style.formal_proof_palomar false in` that was only there for the
GitHub link.

```lean
@[category research solved, AMS 11, formal_proof using lean4 at
  "https://palomar-registry.org/entry.html?id=PALOMAR-2026-10-05-000002"]
theorem some_problem : ... := by
  sorry
```

## The `@[AMS]` attribute

The `AMS` tag provides information about the mathematical subjects a given
statement is related to. We use the main subjects listed in the
[AMS MSC2020](https://mathscinet.ams.org/mathscinet/msc/pdfs/classifications2020.pdf).
Every statement must have at least one `AMS` subject tag.

```lean
@[AMS 11]      -- Number theory
@[AMS 5 11]    -- Combinatorics + Number theory
```

Within a Lean file, you can use the `#AMS` command to list all the possible
values. To determine the subject associated to a tag in VS Code, you can hover
over the number.

## Statements using dependencies beyond Mathlib

Prefer a simple statement using Mathlib in `FormalConjectures/` when it expresses the
source faithfully. Use Frontier when an external library provides substantial definitions
or theory needed for the statement.

Put statements that use dependencies beyond Mathlib in `FormalConjecturesFrontier/`, following
its [README](FormalConjecturesFrontier/README.md). This is a separate Lake library
with the same statement attributes and linters as `FormalConjectures`.

Tau Ceti is currently available. To propose a new dependency, open a
[GitHub issue](https://github.com/google-deepmind/formal-conjectures/issues/new) or start a
thread in the [Formal Conjectures Zulip channel](https://leanprover.zulipchat.com/#narrow/channel/524981-Formal-conjectures)
to discuss it.

Files in `FormalConjectures/` may import only standard libraries and the core FC
libraries (`FormalConjectures`, `FormalConjecturesUtil`, and `FormalConjecturesForMathlib`).

## The `@[question]` attribute

The `question` tag records that the source asks a question rather than makes
a claim. A conjecture is a claim: its author expects it to be true. A question
leaves the answer open. The tag is independent of the `category` attribute,
but it only belongs on a `research open` or `research solved` problem.

There are two kinds of question, written `@[question]` and `@[question value]`.
The attribute checks the form against the statement.

- A yes-or-no question ("Is it true that...?", "Does...?", "Are there...?").
  The Lean statement is the proposition the question asks about. Once the
  question is answered, the statement is the one that holds: unchanged if the
  answer is yes, and negated with `¬` if the answer is no. Keep every
  quantifier inside the statement, so that a negative answer only prepends
  `¬`. Not a question: a conjecture that is merely phrased as one. "Is every
  even integer greater than 2 the sum of two primes?" is Goldbach's
  conjecture, a claim, and is stated without the tag.
- A question that asks for a value ("What is...?", "How large can...be?"),
  written `@[question value]`. The unknown is a definition `<theorem>.answer`,
  see below. Not a question: a conjectured value. "What is $R(5,5)$?" is a
  question, stated as `R(5, 5) = ramsey_5_5.answer` with
  `def ramsey_5_5.answer : ℕ := sorry`;
  "$R(5,5) = 43$" is a claim, stated as `R(5, 5) = 43` without the tag.

```lean
/-- Is every aliquot sequence bounded? Catalan and Dickson conjectured that it is;
Guy and Selfridge conjectured that it is not. -/
@[category research open, question, AMS 11]
theorem catalan_dickson :
    ∀ n, ∃ B, ∀ k, (fun m => ∑ d ∈ m.properDivisors, d)^[k] n ≤ B := by
  sorry

def hadwiger_nelson.answer : ℕ := sorry

/-- What is the chromatic number of the plane? -/
@[category research open, question value, AMS 5]
theorem hadwiger_nelson : UnitDistancePlaneGraph.chromaticNumber = hadwiger_nelson.answer := by
  sorry
```

## The unknown of a value question

Some questions ask for a value, for instance the
[Hadwiger–Nelson problem](https://en.wikipedia.org/wiki/Hadwiger%E2%80%93Nelson_problem)
asks for the minimum number of colours needed to colour the plane such that
no two points exactly one unit distance apart have the same colour. Such a
question is tagged `@[question value]`. Its unknown is a plain definition
named `<theorem>.answer`, declared with `sorry` right before the theorem, and
the theorem refers to it by that name:

```lean
def hadwiger_nelson.answer : ℕ := sorry

/-- What is the chromatic number of the plane? -/
@[category research open, question value, AMS 5]
theorem hadwiger_nelson : UnitDistancePlaneGraph.chromaticNumber = hadwiger_nelson.answer := by
  sorry
```

- Give the definition the type of the unknown. If that type depends on
  parameters of the theorem, make them parameters of the definition and apply
  it to them in the statement.
- Once the question is answered, fill in the definition, for example
  `def foo.answer : ℕ := 5`, and leave the statement unchanged. The proof then
  proves the statement for that value.

### Problems that require answers

Note that filling in the definition together with a proof that the statement
is true *does not* by itself mean that the problem has been solved. For
example, a question of the form "Which natural numbers satisfy the predicate
$P$?" might be formalised as

```lean
def myOpenProblem.answer : Set ℕ := sorry

theorem myOpenProblem : {n : ℕ | P n} = myOpenProblem.answer := by
  sorry
```

and one can provide trivial answers that aren't mathematically interesting,
e.g. the set `{n : ℕ | P n}` itself. The question of whether the answer
provided corresponds to a mathematically meaningful solution of the problem
is outside of the scope of this repository.

## Style guidelines

- One problem per file (variants and special cases may share a file).
- Include a reference comment linking to the source of the conjecture.
- Use `theorem` or `lemma` for problem statements.
- Bespoke definitions are allowed when they help clarify problem statements;
  add basic API tests for them.
- Do not introduce placeholder definitions (e.g. `def foo : Type := sorry` or
  `opaque foo : Type*`), incomplete type annotations, holes, or new axioms. All
  referenced definitions must exist, and all imports must be correct.
- Every statement should have at least one `AMS` subject tag.
- Every file should be put in the corresponding directory of the repository,
  e.g. a problem sourced from Wikipedia should live in
  `FormalConjectures/Wikipedia`.
- When a problem is stated as a yes-or-no question in English, tag it with
  `@[question]` and state the proposition the question asks about:

  ```lean
  /-- English version: "Does P hold?" -/
  @[category research open, question]
  theorem myConjecture : P := by
    sorry
  ```

  This way the informal "Does ...", "Are there ..." or "Is it true that ..."
  is recorded by the tag, and the statement stays a plain proposition. Once
  the question is answered, keep the tag and state what holds: `P` if the
  answer is yes, `¬ P` if the answer is no.

  If the problem is not stated as a question, the following style is preferred:

  ```lean
  /-- English version: "P holds" -/
  theorem myConjecture : P := by
    sorry
  ```

  If the problem has been solved to the negative, then `P` should be replaced
  with `¬ P`.
- Follow the [AI contributions and disclosure](#ai-contributions-and-disclosure) guidelines.
- Use tex for math in comments, e.g. `If $A \subset \mathbb{N}$ has $\sum_{n \in A}\frac 1 n = \infty$`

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

## Code reviews

All submissions, including submissions by project members, require review. We
use GitHub pull requests for this purpose. Consult
[GitHub Help](https://help.github.com/articles/about-pull-requests/) for more
information on using pull requests.

## Managing labels

Any user can add or remove certain labels on pull requests and issues by
leaving a comment. The supported labels are: `awaiting-author`, `WIP`, `Easy`,
and `documentation`.

- **To add a label**: Leave a comment with `+` followed by the exact label
  name on a line by itself. For compatibility, the exact label name without
  `+` also works. For example:
  ```text
  +awaiting-author
  ```
- **To remove a label**: Leave a comment with `-` followed by the exact label
  name on a line by itself. For example:
  ```text
  -awaiting-author
  ```
