/-
Copyright 2026 The Formal Conjectures Authors.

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

import WeilMirrorCrossV1
import WeilReciprocalPairedTestV8
import RHRestrictedWeilBridgeV13

/-!
# The two actual Weil packets in any symmetric log window

Use the reciprocal Mellin packet from V8. The involution exchanges the two
zero moments and reflects the half-density lift. The V28 mixed terms vanish
on each arithmetic pair before integration or summation.
-/

open MeasureTheory Set Complex
open scoped ComplexConjugate
noncomputable section
namespace AEGIS.WeilMirrorCrossV1
open WeilLogCoordinateIsometryV21 WeilWindowExhaustionV1
open WeilMixedClosureV2 WeilMixedAlgebraV2 RestrictedWeilCriterionKernelBridgeV10

def part (g : WeilCompactSmoothGV1) (w : ℂ) : WeilCompactSmoothGV1 :=
  scalePacket (1/2) (addPacket g (scalePacket w (WeilReciprocalCompactSmoothV8 g)))

theorem reciprocal_lift (g : WeilCompactSmoothGV1) (t : ℝ) :
    logLift (WeilReciprocalCompactSmoothV8 g).1 t = logLift g.1 (-t) := by
  unfold logLift
  rw [weil_reciprocal_compact_smooth_coe_v8, WeilReciprocalFnV8,
    ← Real.exp_neg, ← mul_assoc, ← ofReal_mul, ← Real.exp_add,
    show t/2 + -t = -t/2 by ring]

theorem part_lift (g : WeilCompactSmoothGV1) (w : ℂ) (t : ℝ) :
    logLift (part g w).1 t = (logLift g.1 t + w * logLift g.1 (-t))/2 := by
  rw [← reciprocal_lift]
  simp only [logLift, part, scalePacket, addPacket]
  ring

theorem sym_part (g : WeilCompactSmoothGV1) : Sym (part g 1) := by
  intro t
  rw [part_lift, part_lift, neg_neg]
  ring

theorem anti_part (g : WeilCompactSmoothGV1) : Anti (part g (-1)) := by
  intro t
  rw [part_lift, part_lift, neg_neg]
  ring

theorem part_moments {g : WeilCompactSmoothGV1} (h : WeilMomentConditionsV1 g) (w : ℂ) :
    WeilMomentConditionsV1 (part g w) := by
  have hr : WeilMomentConditionsV1 (WeilReciprocalCompactSmoothV8 g) := by
    rw [moment_conditions_iff_mellin_endpoints_zero_v10] at h ⊢
    simp only [weil_reciprocal_compact_smooth_coe_v8, weil_reciprocal_mellin_v8,
      sub_zero, sub_self, h.1, h.2, and_self]
  exact scalePacket_preserves_moments_v10 _ _ (addPacket_preserves_moments_v10 _ _ h
    (scalePacket_preserves_moments_v10 _ _ hr))

theorem part_window {L : ℝ} {g : WeilCompactSmoothGV1} (h : LogWindowContainsV1 g L)
    (w : ℂ) : LogWindowContainsV1 (part g w) L := by
  apply closure_minimal _ isClosed_Icc
  intro t ht
  by_contra hno
  have hr : -t ∉ Icc (-L) L := fun hn =>
    hno ⟨by linarith only [hn.2], by linarith only [hn.1]⟩
  have h1 := image_eq_zero_of_notMem_tsupport (fun he => hno (h he))
  have h2 := image_eq_zero_of_notMem_tsupport (fun he => hr (h he))
  apply ht
  rw [part_lift, h1, h2]
  ring

theorem reconstruct (g : WeilCompactSmoothGV1) :
    addPacket (part g 1) (part g (-1)) = g := by
  apply Subtype.ext
  funext x
  simp only [addPacket, part, scalePacket]
  ring

theorem arithmetic (g : WeilCompactSmoothGV1) :
    WeilExplicitRightSideV1 (WeilAutocorrelationV1 g) =
      WeilExplicitRightSideV1 (WeilAutocorrelationV1 (part g 1)) +
      WeilExplicitRightSideV1 (WeilAutocorrelationV1 (part g (-1))) := by
  have hz := cross_zero (sym_part g) (anti_part g)
  have hz' := (B_hermitian (part g 1) (part g (-1))).trans (by rw [hz, map_zero])
  change B g g = B (part g 1) (part g 1) + B (part g (-1)) (part g (-1))
  conv_lhs => rw [← reconstruct g]
  simp only [B_add_left, B_add_right, hz, hz', zero_add, add_zero]

theorem window {L : ℝ}
    (hs : ∀ g, WeilMomentConditionsV1 g → LogWindowContainsV1 g L → Sym g →
      (WeilExplicitRightSideV1 (WeilAutocorrelationV1 g)).re ≤ 0)
    (ha : ∀ g, WeilMomentConditionsV1 g → LogWindowContainsV1 g L → Anti g →
      (WeilExplicitRightSideV1 (WeilAutocorrelationV1 g)).re ≤ 0) :
    WindowArithmeticNonpositiveV1 L := by
  intro g hm hw
  rw [arithmetic, add_re]
  exact add_nonpos (hs _ (part_moments hm 1) (part_window hw 1) (sym_part g))
    (ha _ (part_moments hm (-1)) (part_window hw (-1)) (anti_part g))

end AEGIS.WeilMirrorCrossV1
#print axioms AEGIS.WeilMirrorCrossV1.part_moments
#print axioms AEGIS.WeilMirrorCrossV1.part_window
#print axioms AEGIS.WeilMirrorCrossV1.arithmetic
#print axioms AEGIS.WeilMirrorCrossV1.window
