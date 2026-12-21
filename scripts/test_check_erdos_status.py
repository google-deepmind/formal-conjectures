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
    categorised_declarations,
    issues_to_close,
    problem_status,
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


class CategorisedDeclarationsTest(unittest.TestCase):
    """The declaration scan that the status check reads a file with.

    A miss here is silent: the problem is simply never compared with
    erdosproblems.com, so nothing reports that it was skipped.
    """

    def test_reads_a_one_line_attribute(self):
        self.assertEqual(
            categorised_declarations(
                "@[category research open, AMS 11]\ntheorem erdos_71 : True := by\n  sorry\n"),
            [("open", "71", "")])

    def test_reads_an_attribute_split_over_lines(self):
        # A `formal_proof` link wraps the block, as in Erdős 1 and 58. The single-line
        # pattern this replaced read neither, so neither problem was ever compared.
        self.assertEqual(
            categorised_declarations(
                '@[category research solved, AMS 5 11, formal_proof using lean4 at\n'
                '  "https://palomar-registry.org/entry.html?id=PALOMAR-2026-10-05-000002"]\n'
                'theorem erdos_1 : True := by\n  sorry\n'),
            [("solved", "1", "")])

    def test_reads_an_attribute_followed_by_a_line_comment(self):
        # Erdős 228 carries a trailing `-- TODO` after the attribute.
        self.assertEqual(
            categorised_declarations(
                "@[category research solved, AMS 12] -- TODO: retag\n"
                "theorem erdos_228 : True := by\n  sorry\n"),
            [("solved", "228", "")])

    def test_reads_a_lemma(self):
        # Erdős 124 states its parts as `lemma`s.
        self.assertEqual(
            categorised_declarations(
                "@[category research solved, AMS 11]\nlemma erdos_124 : True := by\n  sorry\n"),
            [("solved", "124", "")])

    def test_reads_the_suffix_of_a_part(self):
        self.assertEqual(
            categorised_declarations(
                "@[category research open, AMS 11]\ntheorem erdos_143.parts.ii : True := by\n"
                "  sorry\n"),
            [("open", "143", ".parts.ii")])

    def test_ignores_prose_about_the_attribute(self):
        # A docstring may quote the attribute while explaining a category; reading it as
        # one would attribute a statement to a declaration that does not exist.
        self.assertEqual(
            categorised_declarations(
                '/-- Tagged `@[category research open, AMS 11]` until it was solved. -/\n'
                "theorem erdos_71 : True := by\n  rfl\n"),
            [])

    def test_ignores_an_attribute_in_a_string(self):
        self.assertEqual(
            categorised_declarations(
                'def quoted : String := "@[category research open, AMS 11]"\n'
                "theorem erdos_71 : True := by\n  rfl\n"),
            [])

    def test_ignores_a_comment_between_attribute_and_declaration(self):
        # The declaration is still the one the attribute annotates.
        self.assertEqual(
            categorised_declarations(
                "@[category research open, AMS 11]\n-- stated below\n"
                "/- for the reference -/\ntheorem erdos_71 : True := by\n  sorry\n"),
            [("open", "71", "")])

    def test_ignores_a_nested_comment(self):
        # Lean block comments nest, so a naive `-*/` search ends the comment too early.
        self.assertEqual(
            categorised_declarations(
                "/- outer /- inner -/ still a comment @[category research open] -/\n"
                "theorem erdos_71 : True := by\n  rfl\n"),
            [])

    def test_reports_every_declaration_in_the_file(self):
        self.assertEqual(
            categorised_declarations(
                "@[category research open, AMS 11]\ntheorem erdos_71.parts.i : True := by\n"
                "  sorry\n"
                "@[category research solved, AMS 11]\ntheorem erdos_71.parts.ii : True := by\n"
                "  sorry\n"),
            [("open", "71", ".parts.i"), ("solved", "71", ".parts.ii")])

    def test_reads_the_spelling_without_an_underscore(self):
        # Erdős 124 and 170 name their parts `erdos124` and `erdos170`, without the
        # underscore, and both files were missed while only `erdos_N` was read.
        self.assertEqual(
            categorised_declarations(
                "@[category research solved, AMS 11]\nlemma erdos124.zero : True := by\n"
                "  sorry\n"
                "@[category research solved, AMS 11]\nlemma erdos124.ne_zero : True := by\n"
                "  sorry\n"
                "@[category research open, question value, AMS 5 11]\n"
                "lemma erdos170 : True := by\n  sorry\n"),
            [("solved", "124", ".zero"), ("solved", "124", ".ne_zero"),
             ("open", "170", "")])

    def test_skips_a_comment_holding_a_closing_bracket(self):
        # A `]` inside a comment is not the end of the attribute block, so the block still
        # closes after `AMS 11` and the declaration is read.
        self.assertEqual(
            categorised_declarations(
                "@[category research open, /- ] -/ AMS 11]\ntheorem erdos_71 : True := by\n"
                "  sorry\n"),
            [("open", "71", "")])

    def test_skips_a_comment_holding_a_category(self):
        # The category inside the comment is not the category attribute. Reading it reported
        # `open` for a statement the annotation marks `solved`.
        self.assertEqual(
            categorised_declarations(
                "@[AMS 11, /- category research open -/ category research solved]\n"
                "theorem erdos_71 : True := by\n  sorry\n"),
            [("solved", "71", "")])

    def test_skips_a_line_comment_inside_the_attribute(self):
        self.assertEqual(
            categorised_declarations(
                "@[category research open, -- not solved yet\n  AMS 11]\n"
                "theorem erdos_71 : True := by\n  sorry\n"),
            [("open", "71", "")])


if __name__ == "__main__":
    unittest.main()
