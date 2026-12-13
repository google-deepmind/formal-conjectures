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

import CvSL138CheckedPairV1

/-!
# A uniform bound for the two coordinates with the tightest mixed check

The indices refer to the compressed frequency basis of the 13/8 certificate.
No hypothesis about the full matrix witness enters this proof.
-/

namespace AEGIS.CvSL138CheckedPairV1

open Finset
open scoped ComplexConjugate
open CvSL138CentredMatrixV1 CvSL138CentredTransferV1 CvSL138GramFormV1
open CvSL138BoxDataV1

private theorem two_terms {f : Fin 719 → ℂ}
    (hf : ∀ i, i ≠ 24 → i ≠ 715 → f i = 0) :
    (∑ i, f i) = f 24 + f 715 := by
  rw [← sum_subset (subset_univ ({24, 715} : Finset (Fin 719))) (fun i _ hi =>
    hf i (fun e => hi (by simp [e])) (fun e => hi (by simp [e])))]
  rw [sum_insert (by decide), sum_singleton]

private theorem minor (x y : ℂ) (a b c : ℝ)
    (ha : 553 + 1 / 8 ≤ a) (hb : 596 + 1 / 8 ≤ b)
    (hc : -(1 / 8) ≤ c) (hd : c ≤ -(1 / 10)) :
    553 * ‖x‖ ^ 2 + 596 * ‖y‖ ^ 2 ≤
      ((x * conj x * (a : ℂ) + x * conj y * (c : ℂ)) +
        (y * conj x * (c : ℂ) + y * conj y * (b : ℂ))).re := by
  have H (u v : ℝ) :
      553 * u^2 + 596 * v^2 ≤ a * u^2 + 2 * c * u * v + b * v^2 := by
    have h1 := mul_nonneg (sub_nonneg.mpr ha) (sq_nonneg u)
    have h2 := mul_nonneg (sub_nonneg.mpr hb) (sq_nonneg v)
    have h3 := mul_nonneg (show 0 ≤ 1/8 + c by linarith) (sq_nonneg (u+v))
    have h4 := mul_nonneg (show 0 ≤ 1/8 - c by linarith) (sq_nonneg (u-v))
    linarith only [h1,h2,h3,h4]
  simp only [Complex.sq_norm, Complex.normSq_apply, Complex.add_re, Complex.mul_re,
    Complex.ofReal_re, Complex.ofReal_im, Complex.conj_re, Complex.conj_im, mul_zero, sub_zero]
  linarith only [H x.re y.re, H x.im y.im]

theorem pair_lower (z : Fin 719 → ℂ)
    (hz : ∀ i, i ≠ 24 → i ≠ 715 → z i = 0) :
    553 * ‖z 24‖ ^ 2 + 596 * ‖z 715‖ ^ 2 ≤ form lowerForm z := by
  have hr (i : Fin 719) :
      (∑ j, z i * conj (z j) * (lowerForm i j : ℂ)) =
        z i * conj (z 24) * (lowerForm i 24 : ℂ) +
        z i * conj (z 715) * (lowerForm i 715 : ℂ) :=
    two_terms (fun j h k => by simp [hz j h k])
  unfold form
  rw [two_terms (fun i h k => by simp [hz i h k]), hr, hr, lowerForm_symm 715 24]
  exact minor _ _ _ _ _ entries.1 entries.2.1 entries.2.2.1 entries.2.2.2

theorem pair_gap (E : ℤ → ℤ → ℝ) (τ : ℤ → ℝ)
    (hE : ∀ (m : ℤ) (n : Band), m ∈ Icc (-1500 : ℤ) 1500 →
      |E m n - entryMid m n| ≤ entryRadius m n)
    (hτ : ∀ n : Band, |τ n - midpoint (tauBox n)| ≤ radius (tauBox n))
    (z : Fin 719 → ℂ) (hz : ∀ i, i ≠ 24 → i ≠ 715 → z i = 0) :
    553 * ‖z 24‖ ^ 2 + 596 * ‖z 715‖ ^ 2 ≤ form (compressedGap E τ) z :=
  (pair_lower z hz).trans (transport E τ hE hτ z)

end AEGIS.CvSL138CheckedPairV1
#print axioms AEGIS.CvSL138CheckedPairV1.pair_lower
#print axioms AEGIS.CvSL138CheckedPairV1.pair_gap
