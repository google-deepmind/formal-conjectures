# Copyright 2026 The Formal Conjectures Authors.
# SPDX-License-Identifier: Apache-2.0
"""Fail-closed tests for the exact target."""
import sys
import unittest
from pathlib import Path
sys.path.insert(0, str(Path(__file__).parent))
from rh_official_target_gate import (
    GOAL, KERNEL_CHECK, OFFICIAL_AUDIT, TYPE_CHECK, classify, direct_source_disposition,
)

SOURCE = """import FormalConjecturesUtil
namespace RiemannHypothesis
theorem riemannHypothesis : RiemannHypothesis := by
  apply AEGIS.RHRestrictedWeilCriterionV13.restricted_weil_criterion_v13
end RiemannHypothesis
namespace GRH
theorem generalized_riemann_hypothesis : False := by
  sorry
end GRH
"""
EXPECTED = f"""FormalConjectures/Millennium/RiemannHypothesis.lean:59:49: error: unsolved goals
⊢ {GOAL}
FormalConjectures/Millennium/RiemannHypothesis.lean:81:8: warning: declaration uses sorry
"""

STANDARD_REPORT = "'RiemannHypothesis.riemannHypothesis' depends on axioms: [propext, Classical.choice, Quot.sound]"
NO_AXIOMS = "'RiemannHypothesis.riemannHypothesis' does not depend on any axioms"


class TargetGateTests(unittest.TestCase):
    def test_exact_residual_is_open_not_success(self):
        self.assertEqual(classify(SOURCE, EXPECTED, 1)[0], "OPEN_UNIVERSAL_ZERO_QUADRATIC")
    def test_proved_693_window_remainder_stays_open(self):
        log = (
            "FormalConjectures/Millennium/RiemannHypothesis.lean:60:49: error: unsolved goals\n"
            "⊢ ∀ (L : ℝ), 693 / 2000 < L → "
            "AEGIS.WeilWindowExhaustionV1.WindowArithmeticNonpositiveV1 L\n"
        )
        source = SOURCE.replace(
            "import FormalConjecturesUtil",
            "import FormalConjecturesUtil\nimport RHSmallWindowCanonicalJoinV1").replace(
            "apply AEGIS.RHRestrictedWeilCriterionV13.restricted_weil_criterion_v13",
            "apply AEGIS.RHSmallWindowCanonicalJoinV1.riemannHypothesis_of_above_693_over_2000_v1")
        self.assertEqual(classify(source, log, 1)[0], "OPEN_PROVED_WINDOW_COMPLEMENT")
        self.assertEqual(classify(SOURCE, log, 1)[0], "COMPILER_FAILURE_UNEXPECTED")

    def test_unverified_large_window_source_is_not_rh(self):
        log = (
            "error: unsolved goals\n"
            "⊢ ∀ L : ℝ, 694 / 2000 < L → "
            "AEGIS.WeilWindowExhaustionV1.WindowArithmeticNonpositiveV1 L\n"
        )
        self.assertEqual(classify(SOURCE, log, 1)[0], "COMPILER_FAILURE_UNEXPECTED")

    def test_extra_goal_with_693_window_fails_closed(self):
        log = (
            "error: unsolved goals\n"
            "⊢ ∀ L : ℝ, 693 / 2000 < L → "
            "AEGIS.WeilWindowExhaustionV1.WindowArithmeticNonpositiveV1 L\n"
            "⊢ False\n"
        )
        self.assertEqual(classify(SOURCE, log, 1)[0], "COMPILER_FAILURE_UNEXPECTED")

    def test_correct_residual_with_additional_error_fails(self):
        self.assertEqual(classify(SOURCE, EXPECTED + "error: unknown identifier x\n", 1)[0], "COMPILER_FAILURE_UNEXPECTED")
    def test_different_residual_fails(self):
        self.assertEqual(classify(SOURCE, EXPECTED.replace(GOAL, "True"), 1)[0], "COMPILER_FAILURE_UNEXPECTED")
    def test_two_goals_fail(self):
        self.assertEqual(classify(SOURCE, EXPECTED + f"⊢ {GOAL}\n", 1)[0], "COMPILER_FAILURE_UNEXPECTED")
    def test_success_without_ax_check_not_promoted(self):
        self.assertEqual(classify(SOURCE, "GRH warning: sorry", 0)[0], "COMPILED_AWAITING_AXIOM_AUDIT")
    def test_standard_axioms_closed(self):
        for report in (STANDARD_REPORT, NO_AXIOMS):
            audit = "\n".join([TYPE_CHECK, report, KERNEL_CHECK])
            self.assertEqual(classify(SOURCE, "", 0, audit)[0], "FORMAL_RH_CLOSED")

    def test_shadowed_theorem_name_does_not_close_the_gate(self):
        shadow = SOURCE.replace("namespace RiemannHypothesis",
                                "namespace RiemannHypothesis\ndef RiemannHypothesis : Prop := True")
        shadow = shadow.replace("apply AEGIS.RHRestrictedWeilCriterionV13.restricted_weil_criterion_v13",
                                "exact True.intro")
        self.assertEqual(classify(shadow, "", 0, NO_AXIOMS)[0], "OFFICIAL_RH_TYPE_UNVERIFIED")
        self.assertIn("example : _root_.RiemannHypothesis := _root_.RiemannHypothesis.riemannHypothesis",
                      OFFICIAL_AUDIT)
        self.assertIn("thm.type.isConstOf expected", OFFICIAL_AUDIT)

    def test_missing_kernel_or_duplicate_reports_rejected(self):
        audit = "\n".join([TYPE_CHECK, STANDARD_REPORT])
        self.assertEqual(classify(SOURCE, "", 0, audit)[0], "OFFICIAL_RH_KERNEL_UNVERIFIED")
        duplicate = "\n".join([audit, NO_AXIOMS, KERNEL_CHECK])
        self.assertEqual(classify(SOURCE, "", 0, duplicate)[0], "AXIOM_AUDIT_FAILED")

    def test_legacy_imports_are_incompatible_with_module_header(self):
        for root in ("RHRestrictedWeilCriterionV13", "RHSmallWindowCanonicalJoinV1"):
            for mode in ("import", "public import"):
                src = f"module\n{mode} {root}\n" + SOURCE
                self.assertEqual(direct_source_disposition(src, require_bridge=False),
                                 "OFFICIAL_RH_LEGACY_IMPORT_IN_MODULE")
        qualified = SOURCE.replace(" : RiemannHypothesis :=", " : _root_.RiemannHypothesis :=")
        self.assertEqual(direct_source_disposition("module\n" + qualified, require_bridge=False),
                         "DIRECT_SOURCE_READY_FOR_COMPILATION")

    def test_extra_axiom_rejected(self):
        self.assertEqual(classify(SOURCE, "", 0, "'RiemannHypothesis.riemannHypothesis' depends on axioms: [propext, AEGIS.rh_ax]")[0], "AXIOM_AUDIT_FAILED")
    def test_sorryax_rejected(self):
        self.assertEqual(classify(SOURCE, "", 0, "'RiemannHypothesis.riemannHypothesis' depends on axioms: [sorryAx]")[0], "AXIOM_AUDIT_FAILED")
    def test_missing_axiom_probe_rejected(self):
        self.assertEqual(classify(SOURCE, "", 0, "")[0], "AXIOM_AUDIT_MISSING")
    def test_direct_source_preflight_checks_the_named_theorem_and_import(self):
        bridge = "import RHRestrictedWeilCriterionV13\n"
        self.assertEqual(direct_source_disposition(bridge + SOURCE),
                         "DIRECT_SOURCE_READY_FOR_COMPILATION")
        self.assertEqual(direct_source_disposition("public " + bridge + SOURCE),
                         "DIRECT_SOURCE_READY_FOR_COMPILATION")
        self.assertEqual(direct_source_disposition(SOURCE), "DIRECT_BRIDGE_IMPORT_MISSING")
        self.assertEqual(direct_source_disposition(SOURCE, require_bridge=False),
                         "DIRECT_SOURCE_READY_FOR_COMPILATION")
        stub = SOURCE.replace("  apply AEGIS.RHRestrictedWeilCriterionV13.restricted_weil_criterion_v13",
                              "  sorry")
        self.assertEqual(direct_source_disposition(stub), "OFFICIAL_RH_PLACEHOLDER")
        self.assertEqual(direct_source_disposition(bridge + stub), "OFFICIAL_RH_PLACEHOLDER")
        self.assertEqual(direct_source_disposition(bridge), "OFFICIAL_RH_DECLARATION_MISSING")
    def test_placeholder_in_rh_rejected(self):
        source = SOURCE.replace("  apply AEGIS.RHRestrictedWeilCriterionV13.restricted_weil_criterion_v13", "  sorry")
        self.assertEqual(classify(source, "", 0)[0], "TARGET_SOURCE_INVALID")
    def test_grh_sorry_not_rh_placeholder(self):
        self.assertEqual(classify(SOURCE, EXPECTED, 1)[0], "OPEN_UNIVERSAL_ZERO_QUADRATIC")
    def test_success_with_compiler_error_rejected(self):
        self.assertEqual(classify(SOURCE, "error: unknown identifier x", 0)[0], "COMPILER_OUTPUT_INVALID")

if __name__ == "__main__":
    unittest.main()
