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

import WeilShiftChainV1

/-! The sine weights solve the edge constraints with equality at every edge.
The same constants apply to all moment-zero packets and to each parity. -/
noncomputable section
namespace AEGIS.WeilShiftChainV1
open WeilWidthArchCorrelationV25 WeilWindowExhaustionV1 WeilDisjointEnergyV2
set_option maxHeartbeats 800000

theorem sine (g : WeilCompactSmoothGV1) {L u : ℝ} (hw : LogWindowContainsV1 g L)
    (hu : 0 < u) {N : ℕ} (hn : 0 < N) (hspan : 2 * L < N * u) :
    ‖logCorrelationV25 g u‖ ≤ Real.cos (Real.pi / (N + 1)) * energy g.1 := by
  let θ : ℝ := Real.pi / (N + 1)
  let s (i : ℕ) := Real.sin (i * θ)
  let b := 2 * Real.cos θ
  have ht : 0 < θ := by unfold θ; positivity
  have htop : ((N : ℝ)+1) * θ = Real.pi := by
    unfold θ
    field_simp
  have hp (i : ℕ) (hi : i < N) : 0 < s (i+1) := by
    apply Real.sin_pos_of_pos_of_lt_pi (by positivity)
    rw [← htop]
    exact mul_lt_mul_of_pos_right (by push_cast; exact add_lt_add_left (by exact_mod_cast hi) _) ht
  have hz (i : ℕ) (hi : i ≤ N+1) : 0 ≤ s i := by
    apply Real.sin_nonneg_of_nonneg_of_le_pi (by positivity)
    rw [← htop]
    exact mul_le_mul_of_nonneg_right (by exact_mod_cast hi) ht.le
  have eq (i : ℕ) : s (i+2) + s i = b * s (i+1) := by
    let a := ((i : ℝ)+1) * θ
    unfold s b
    push_cast
    rw [show ((i:ℝ)+2) * θ = a + θ by unfold a; ring,
        show (i:ℝ)*θ = a - θ by unfold a; ring, Real.sin_add, Real.sin_sub]
    unfold a
    ring
  have hb : 0 ≤ b := by
    apply nonneg_of_mul_nonneg_left _ (hp 0 hn)
    rw [← eq 0]
    exact add_nonneg (hz _ (by omega)) (hz _ (by omega))
  let w (i : ℕ) := if i < N then s (i+2) / s (i+1) else 0
  have hr : ∀ i, 0 ≤ w i ∧ w i ≤ b := by
    intro i
    unfold w
    split
    next h =>
      refine ⟨div_nonneg (hz _ (by omega)) (hp i h).le, (div_le_iff₀ (hp i h)).mpr ?_⟩
      linarith only [eq i, hz i (by omega)]
    next => exact ⟨le_rfl, hb⟩
  have he : ∀ i : ℕ, i + 1 < N → 1 ≤ w i * (b - w (i+1)) := by
    intro i hi
    have h1 := hp i (by omega)
    have h2 : 0 < s (i+2) := hp _ hi
    simp only [w, if_pos hi, if_pos (show i < N by omega)]
    apply le_of_eq
    field_simp
    linarith only [eq (i+1)]
  have hh := chain g hw hu N hspan b w hr he
  unfold b θ at hh
  linarith only [hh]

end AEGIS.WeilShiftChainV1
#print axioms AEGIS.WeilShiftChainV1.sine
