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

"""Tests for how `check_erdos_status.py` reads upstream statuses and closes issues."""

import contextlib
import io
import unittest

from check_erdos_status import (
    issues_to_close,
    problem_status,
    scan_lean_content,
    yaml_status_to_category,
)


def issue(number, problem, repo="solved", site="formally solved"):
    return {
        "number": number,
        "title": f"Erdős Problem {problem}: status mismatch "
                 f"(repo={repo}, erdosproblems.com={site})",
    }


def category(problem):
    """The category the script reads a YAML problem as, with any warning discarded."""
    return category_and_warning(problem)[0]


def category_and_warning(problem):
    """The category the script reads a YAML problem as, and what it wrote to stderr."""
    with contextlib.redirect_stderr(io.StringIO()) as warning:
        return yaml_status_to_category(*problem_status(problem)), warning.getvalue()


class ProblemStatusTest(unittest.TestCase):

    def test_reads_both_status_fields(self):
        self.assertEqual(
            category({"informal_status": {"state": "proved"},
                      "formal_status": {"state": "Lean"}}), "formally solved")

    def test_a_missing_formal_status_claims_no_formalisation(self):
        # A guessed formalisation attaches the `formalisation exists elsewhere` label
        # to an issue with nothing behind it.
        self.assertEqual(category({"informal_status": {"state": "proved"}}), "solved")

    def test_a_null_formal_status_block_claims_no_formalisation(self):
        # PyYAML turns `formal_status:` with no body into None, so the `or {}` guard
        # carries this case. Without it the script dies on an AttributeError.
        self.assertEqual(
            category({"informal_status": {"state": "proved"}, "formal_status": None}),
            "solved")

    def test_a_null_formal_state_claims_no_formalisation(self):
        # `state:` with no value is a present key, so a `.get` default never fires for
        # it. Read as a formalisation, it labels an issue with a proof that is not there.
        self.assertEqual(
            category({"informal_status": {"state": "proved"},
                      "formal_status": {"state": None}}), "solved")

    def test_a_missing_informal_status_warns_and_is_unreadable(self):
        # Not "open". A real status for an absent field is a positive claim: if upstream
        # ever renames this field, every problem reads as open. That reports 205 false
        # mismatches and makes every open problem's issue closable. The warning is the
        # only signal a human gets, so assert that half of warn-and-skip too.
        cat, warning = category_and_warning({"formal_status": {"state": "Lean"}})
        self.assertIsNone(cat)
        self.assertIn("unrecognized YAML informal status state", warning)

    def test_a_null_status_block_is_unreadable(self):
        # PyYAML turns `informal_status:` with no body into None, not into {}.
        self.assertIsNone(category({"informal_status": None}))


class YamlStatusToCategoryTest(unittest.TestCase):

    def test_reads_an_unsettled_problem_as_open(self):
        self.assertEqual(yaml_status_to_category("open", "unformalized"), "open")

    def test_reads_a_settled_problem_with_no_formalisation_as_solved(self):
        self.assertEqual(yaml_status_to_category("proved", "unformalized"), "solved")

    def test_a_lean_proof_makes_a_settled_problem_formally_solved(self):
        self.assertEqual(yaml_status_to_category("proved", "Lean"), "formally solved")

    def test_any_formal_state_other_than_unformalized_counts(self):
        # Upstream writes both 'Lean' and 'formalized', and CONTRIBUTING.md documents
        # only 'Lean'. A match on that spelling alone skipped Erdős 1, 74 and 126.
        self.assertEqual(
            yaml_status_to_category("disproved", "formalized"), "formally solved")

    def test_a_formalised_open_problem_is_still_open(self):
        # `scan_lean_files` calls a problem here 'formally solved' only when it is
        # solved AND carries a formal_proof, so an open problem with a Lean statement
        # of it must stay open on both sides. 26 problems in this repository are open
        # and carry a formal_proof; the other reading mismatches every one of them.
        self.assertEqual(yaml_status_to_category("open", "Lean"), "open")

    def test_the_other_open_states_are_open(self):
        self.assertEqual(
            [yaml_status_to_category(s, "unformalized")
             for s in ("falsifiable", "verifiable")],
            ["open", "open"])

    def test_decidable_is_open(self):
        # Upstream defines it as "both falsifiable and verifiable, but not yet solved".
        # Both of those are open above, so their conjunction cannot be solved. Read as
        # solved, it kept false sync issues open for Erdős 506 and 742.
        self.assertEqual(yaml_status_to_category("decidable", "unformalized"), "open")

    def test_the_set_theoretic_undecided_states_are_open(self):
        # Upstream defines both as "open in general", with a model of set theory that
        # settles the problem one way. Read as solved, they mismatch every repository
        # file that correctly says open, as they did for Erdős 1176.
        self.assertEqual(
            [yaml_status_to_category(s, "unformalized")
             for s in ("not provable", "not disprovable")],
            ["open", "open"])

    def test_independence_is_a_resolution(self):
        # The one set-theoretic state that settles a problem, so it stays solved.
        # Erdős 1119 is `research solved` in this repository and agrees.
        self.assertEqual(
            yaml_status_to_category("independent", "unformalized"), "solved")

    def test_it_reads_the_informal_state_first(self):
        # Both arguments are strings, so swapping them at a call site type-checks.
        # Reversed, nothing classifies and the script acts on nothing.
        with contextlib.redirect_stderr(io.StringIO()):
            self.assertIsNone(yaml_status_to_category("unformalized", "open"))

    def test_an_unknown_informal_state_is_unreadable(self):
        # None, not a guess. `classifiable` turns this into "leave the issue alone".
        # The warning goes to stderr; swallow it so it does not read as a failure.
        with contextlib.redirect_stderr(io.StringIO()) as warning:
            self.assertIsNone(yaml_status_to_category("something new", "unformalized"))
        self.assertIn("something new", warning.getvalue())


class IssuesToCloseTest(unittest.TestCase):

    def test_closes_when_the_mismatch_is_gone(self):
        self.assertEqual(
            issues_to_close([issue(100, "71")], still_open=set(), known={"71"}), [100])

    def test_keeps_one_that_still_mismatches(self):
        self.assertEqual(
            issues_to_close([issue(100, "71")], still_open={"71"}, known={"71"}), [])

    def test_keeps_one_whose_status_cannot_be_read(self):
        # A problem missing from `known` is one the classifier returned None for.
        # That is "we cannot tell", which must not be read as "resolved".
        self.assertEqual(
            issues_to_close([issue(100, "71")], still_open=set(), known=set()), [])

    def test_compares_problem_numbers_as_strings(self):
        # `find_mismatches` keys problems by string; comparing an int against that set
        # silently matches nothing and would close everything.
        self.assertEqual(
            issues_to_close([issue(100, "71")], still_open={"71"}, known={"71"}), [])

    def test_ignores_issues_with_an_unrelated_title(self):
        self.assertEqual(
            issues_to_close([{"number": 100, "title": "Something else entirely"}],
                            still_open=set(), known={"71"}), [])

    def test_handles_several_at_once(self):
        issues = [issue(1, "71"), issue(2, "209"), issue(3, "353")]
        self.assertEqual(
            issues_to_close(issues, still_open={"209"}, known={"71", "209"}), [1])


class ScanLeanContentTest(unittest.TestCase):
    def test_multiline_attribute_and_formal_proof(self):
        content = (
            "@[category research solved,\n"
            '  formal_proof using lean4 at "https://example.com/1",\n'
            "  AMS 5 11]\n"
            "theorem erdos_1 (n : Nat) : True := by sorry\n"
        )
        self.assertEqual(scan_lean_content(content, "1"), "formally solved")

    def test_inline_comment_after_attribute(self):
        content = (
            "@[category research solved, AMS 5] -- TODO(someone): verify\n"
            "theorem erdos_228 : True := by sorry\n"
        )
        self.assertEqual(scan_lean_content(content, "228"), "solved")

    def test_lemma_without_underscore(self):
        content = (
            "@[category research open, AMS 5]\n"
            "lemma erdos170 : True := by sorry\n"
        )
        self.assertEqual(scan_lean_content(content, "170"), "open")

    def test_category_not_first_and_stacked_attributes(self):
        content = (
            "@[AMS 11,\n"
            "  category research open]\n"
            '@[formal_proof using lean4 at "https://example.com/99"]\n'
            "noncomputable theorem erdos_99.parts.i : True := by sorry\n"
        )
        self.assertEqual(scan_lean_content(content, "99"), "open")

    def test_ignores_variants_only_and_other_problem_numbers(self):
        content = (
            "@[category research open, AMS 5]\n"
            "theorem erdos_42.variants.weak : True := by sorry\n"
            "@[category research solved, AMS 5]\n"
            "theorem erdos_43 : True := by sorry\n"
        )
        self.assertIsNone(scan_lean_content(content, "42"))

    def test_does_not_confuse_erdos_1_with_erdos_10(self):
        content = (
            "@[category research solved, AMS 5]\n"
            "theorem erdos_10 : True := by sorry\n"
        )
        self.assertIsNone(scan_lean_content(content, "1"))

    def test_ignores_comments_between_and_inside_attributes(self):
        content = (
            "@[simp] -- Previously category research open\n"
            "@[category research solved, AMS 5]\n"
            "theorem erdos_42 : True := by sorry\n"
        )
        self.assertEqual(scan_lean_content(content, "42"), "solved")

        multiline = (
            "@[simp, -- category research open\n"
            "  category research solved,\n"
            '  formal_proof using lean4 at "https://example.com/category research open"]\n'
            "theorem erdos_43 : True := by sorry\n"
        )
        self.assertEqual(scan_lean_content(multiline, "43"), "formally solved")

    def test_ignores_attribute_and_bracket_syntax_in_comments(self):
        inter_attr = (
            "@[simp] -- Previously @[category research open]\n"
            "@[category research solved, AMS 5]\n"
            "theorem erdos_42 : True := by sorry\n"
        )
        self.assertEqual(scan_lean_content(inter_attr, "42"), "solved")

        closing_bracket_in_comment = (
            "@[category research solved, -- closing ]\n"
            "  AMS 5]\n"
            "theorem erdos_42 : True := by sorry\n"
        )
        self.assertEqual(scan_lean_content(closing_bracket_in_comment, "42"), "solved")

        nested_block = (
            "/- outer /- @[category research open] -/ [still comment] -/\n"
            '@[category research solved, formal_proof using lean4 at "https://example.com/--]"]\n'
            "theorem erdos_44 : True := by sorry\n"
        )
        self.assertEqual(scan_lean_content(nested_block, "44"), "formally solved")


LINK = 'formal_proof using lean4 at "https://example.com/proof"'


def theorem(name, category="solved", link=False, proof="by\n  sorry"):
    """A Lean theorem with a category attribute and, if `link`, a `formal_proof` link."""
    attributes = f"category research {category}, AMS 5" + (f",\n  {LINK}" if link else "")
    return f"@[{attributes}]\ntheorem {name} : True := {proof}\n"


class FormalProofScopeTest(unittest.TestCase):
    """Only a theorem's own formal proof, linked or inline, makes it 'formally solved'."""

    def scan(self, *declarations):
        """The status the script reads for problem 71 from a file with these declarations."""
        return scan_lean_content("\n".join(declarations), "71")

    def test_a_link_on_a_variant_does_not_count_for_the_main_theorem(self):
        # Erdős 1015 had this shape: only its variants had a `formal_proof` link.
        self.assertEqual(
            self.scan(theorem("erdos_71"), theorem("erdos_71.variants.weak", link=True)),
            "solved")

    def test_a_multiline_link_on_the_main_theorem_counts_before_an_unlinked_one(self):
        # Erdős 505 has this shape. A scanner that skips the multiline block reads only
        # `small_dim` and reports 'solved'.
        content = (
            "@[category research solved, AMS 52,\n"
            "  formal_proof using lean4 at\n"
            '    "https://example.com/Erdos505.lean#L1153"]\n'
            "theorem erdos_505 : type_of% borsuk_conjecture.not_forall := by\n"
            "  sorry\n\n"
            "@[category research solved, AMS 52]\n"
            "theorem erdos_505.small_dim (n : ℕ) (hn : n ≤ 3) : BorsukConjecture n := by\n"
            "  sorry\n"
        )
        self.assertEqual(scan_lean_content(content, "505"), "formally solved")

    def test_a_link_on_one_part_does_not_count_for_the_others(self):
        self.assertEqual(
            self.scan(theorem("erdos_71.parts.i", link=True), theorem("erdos_71.parts.ii")),
            "solved")

    def test_links_on_every_part_count(self):
        self.assertEqual(
            self.scan(theorem("erdos_71.parts.i", link=True),
                      theorem("erdos_71.parts.ii", link=True)),
            "formally solved")

    def test_a_formal_proof_does_not_upgrade_an_open_theorem(self):
        self.assertEqual(self.scan(theorem("erdos_71", "open", link=True)), "open")
        self.assertEqual(self.scan(theorem("erdos_71", "open", proof="trivial")), "open")

    def test_an_inline_proof_counts(self):
        # Erdős 399 has this shape: no link, a complete proof, and `sorry` in a variant.
        content = (
            "@[category research solved, AMS 11]\n"
            "theorem erdos_399 :\n"
            "    ∃ (n x y k : ℕ), 1 < x * y ∧ 2 < k ∧ n ! + y ^ k = x ^ k := by\n"
            "  exact ⟨10, 48, 36, 4, by decide⟩\n\n"
            "/-- A variant. -/\n"
            "@[category research solved, AMS 11]\n"
            "theorem erdos_399.variants.cambie : True := by\n"
            "  sorry\n"
        )
        self.assertEqual(scan_lean_content(content, "399"), "formally solved")

    def test_a_partial_inline_proof_does_not_count(self):
        proof = "by\n  have h : True := by sorry\n  exact h"
        self.assertEqual(self.scan(theorem("erdos_71", proof=proof)), "solved")

    def test_sorry_in_a_comment_does_not_make_a_proof_partial(self):
        proof = "by\n  -- no sorry here\n  trivial"
        self.assertEqual(self.scan(theorem("erdos_71", proof=proof)), "formally solved")

    def test_an_inline_proof_from_an_unproved_theorem_does_not_count(self):
        # Erdős 131 has this shape: its proof uses a variant that is `sorry`.
        self.assertEqual(
            self.scan(theorem("erdos_71.variants.bound"),
                      theorem("erdos_71", proof="erdos_71.variants.bound")),
            "solved")

    def test_an_unproved_theorem_counts_through_a_helper(self):
        self.assertEqual(
            self.scan(theorem("erdos_71.variants.bound"),
                      "private lemma helper : True := erdos_71.variants.bound.trans\n",
                      theorem("erdos_71", proof="by\n  exact helper")),
            "solved")

    def test_an_inline_proof_from_a_linked_theorem_counts(self):
        # Erdős 1128 has this shape: its proof uses a `sorry` lemma that has a link.
        self.assertEqual(
            self.scan(theorem("erdos_71.key", link=True),
                      theorem("erdos_71", proof="erdos_71.key")),
            "formally solved")

    def test_a_statement_with_an_unknown_answer_has_no_inline_proof(self):
        self.assertEqual(
            self.scan("def erdos_71.answer : Prop := sorry\n",
                      "@[category research solved, AMS 5]\n"
                      "theorem erdos_71 : erdos_71.answer ↔ True := by simp\n"),
            "solved")

    def test_an_inline_proof_does_not_count_when_another_problem_file_is_imported(self):
        # The imported theorem may be `sorry`, and this scan cannot see it.
        main = theorem("erdos_71", proof="Other.theorem")
        problem_import = "public import FormalConjectures.Wikipedia.Other\n"
        self.assertEqual(self.scan(problem_import, main), "solved")
        self.assertEqual(
            self.scan("public import FormalConjecturesUtil\n", main), "formally solved")


if __name__ == "__main__":
    unittest.main()
