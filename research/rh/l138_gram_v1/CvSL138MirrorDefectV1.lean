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

import CvSL138MirrorGapV1

/-!
# The asymmetric pivot in the actual certificate

For even and odd full-band lifts the centre cross term vanishes. The
compressed form still couples the two sectors through frequency 1.
A direct endpoint check also disproves ordinary index reversal.
-/
namespace AEGIS.CvSL138MirrorV1
open Finset CvSL138CentredMatrixV1 CvSL138GramFormV1 CvSL138GapBoundV1
open CvSL138FrequencyBasisV1 CvSL138PerturbationV1
open CvSL138CentreFastV1 CvSL138CentreIntervalV1 CvSL138IntegerCheckV1
open scoped ComplexConjugate

noncomputable section
set_option maxRecDepth 100000
set_option maxHeartbeats 0

theorem reversal_fails :
    1/400 < lowerForm 718 718 - lowerForm 0 0 := by
  have h : enclosed (lowerFast 0 0) ⟨3246217405341410802057358395525276087, 1⟩ = true := by
    decide +kernel
  have k : enclosed (lowerFast 718 718) ⟨3246230600510041426551800912275539525, 1⟩ = true := by
    decide +kernel
  rw [lowerFast_eq] at h k
  have a := (abs_le.mp (lower_mem_entry 0 0 _ h)).2
  have b := (abs_le.mp (lower_mem_entry 718 718 _ k)).1
  norm_num [matrixBits] at a b
  linarith only [a,b]

theorem lift_add (u v : Fin 719 → ℂ) : lift (u + v) = lift u + lift v := by
  funext n
  simp only [lift, rowEval, Pi.add_apply, mul_add, sum_add_distrib]

theorem lower_full (u : Fin 719 → ℂ) :
    form lowerForm u =
      sector (lift u) + allowance * (‖lift u p0‖^2 + ‖lift u p1‖^2) := by
  rw [lower_identity]
  unfold sector
  rw [form_even_odd centre centre_reflect (lift u), energy_split (lift u)]
  ring

theorem rank_one (u v : Fin 719 → ℂ)
    (hu : ∀ i, lift u (back i) = lift u i)
    (hv : ∀ i, lift v (back i) = -lift v i) :
    form lowerForm (u + v) - form lowerForm u - form lowerForm v =
      2 * allowance * (lift u p1 * conj (lift v p1)).re := by
  have h0 : lift v p0 = 0 := by
    have e : back p0 = p0 := Subtype.ext (neg_zero : -(0 : ℤ) = 0)
    have t := hv p0
    rw [e] at t
    exact add_self_eq_zero.mp (eq_neg_iff_add_eq_zero.mp t)
  have he : even (lift (u + v)) = lift u := by
    funext i
    rw [even, lift_add, Pi.add_apply, Pi.add_apply, hu, hv]
    ring
  have ho : odd (lift (u + v)) = lift v := by
    funext i
    rw [odd, lift_add, Pi.add_apply, Pi.add_apply, hu, hv]
    ring
  rw [lower_identity, he, ho, lower_full u, lower_full v, lift_add, Pi.add_apply,
    Pi.add_apply, h0]
  simp only [Complex.sq_norm, Complex.normSq_apply, Complex.add_re, Complex.add_im,
    Complex.zero_re, Complex.zero_im, Complex.mul_re, Complex.conj_re, Complex.conj_im]
  ring

end
end AEGIS.CvSL138MirrorV1
#print axioms AEGIS.CvSL138MirrorV1.reversal_fails
#print axioms AEGIS.CvSL138MirrorV1.rank_one
