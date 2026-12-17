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
module

public import FormalConjecturesUtil

/-!
# Ternary Legendre pairs

A ternary Legendre pair consists of two words over the complex cube roots of unity whose
periodic autocorrelations sum to $-2$ at each nonzero shift. Kotsireas, Liu and Winterhof
conjecture that such pairs exist at every length $\ell\equiv -1\pmod 3$.

*Reference:* I. S. Kotsireas, H. Liu and A. Winterhof,
[$k$-ary Legendre pairs](https://arxiv.org/abs/2611.31067), equation (1) and Conjecture 10.
-/

@[expose] public section

namespace Arxiv.«2611.31067»

open scoped ComplexConjugate

/-- Periodic autocorrelation at shift $s$, with the shifted entry conjugated. -/
noncomputable def periodicAutocorrelation {ℓ : ℕ} (a : Fin ℓ → ℂ) (s : Fin ℓ) : ℂ :=
  ∑ j : Fin ℓ, a j * conj (a (j + s))

/-- A pair of words over the cube roots of unity satisfying the Legendre correlation condition.
As noted after equation (1), the condition extends to all nonzero shifts. -/
def IsTernaryLegendrePair {ℓ : ℕ} (a b : Fin ℓ → ℂ) : Prop :=
  2 ≤ ℓ ∧ (∀ j, a j ^ 3 = 1) ∧ (∀ j, b j ^ 3 = 1) ∧
    ∀ s : Fin ℓ, s.val ≠ 0 →
      periodicAutocorrelation a s + periodicAutocorrelation b s = -2

/-- At shift one the last term pairs the last entry with the conjugate of the first. -/
@[category test, AMS 5 94]
theorem autocorrelation_three (a b c : ℂ) :
    periodicAutocorrelation ![a, b, c] 1 = a * conj b + b * conj c + c * conj a := by
  rw [periodicAutocorrelation, Fin.sum_univ_three]
  rfl

/-- The length restriction excludes the cases with no nonzero shifts. -/
@[category API, AMS 5 94]
theorem not_pair_of_length_lt_two {ℓ : ℕ} (hℓ : ℓ < 2) (a b : Fin ℓ → ℂ) :
    ¬ IsTernaryLegendrePair a b := fun h => (not_le_of_gt hℓ) h.1

/-- Two copies of $(1,\omega)$ work at length two for a primitive cube root $\omega$. -/
@[category test, AMS 5 94]
theorem pair_length_two : ∃ a : Fin 2 → ℂ, IsTernaryLegendrePair a a := by
  obtain ⟨ω, hω⟩ : ∃ ω : ℂ, IsPrimitiveRoot ω 3 :=
    ⟨_, Complex.isPrimitiveRoot_exp 3 (by decide)⟩
  have hsum : 1 + ω + ω ^ 2 = 0 := by
    simpa [Finset.sum_range_succ] using hω.geom_sum_eq_zero (by decide)
  have hconj : conj ω = ω ^ 2 := by
    rw [← Complex.inv_eq_conj (hω.norm'_eq_one (by decide))]
    apply inv_eq_of_mul_eq_one_right
    exact (pow_succ' ω 2).symm.trans hω.pow_eq_one
  have hword : ∀ j : Fin 2, ![1, ω] j ^ 3 = 1 := by
    intro j
    fin_cases j
    · exact one_pow 3
    · exact hω.pow_eq_one
  have hshift : periodicAutocorrelation ![1, ω] 1 = -1 := by
    rw [periodicAutocorrelation, Fin.sum_univ_two]
    change 1 * conj ω + ω * conj 1 = -1
    rw [one_mul, map_one, mul_one, hconj]
    linear_combination hsum
  refine ⟨![1, ω], by decide, hword, hword, ?_⟩
  intro s hs
  fin_cases s
  · exact (hs rfl).elim
  · change periodicAutocorrelation ![1, ω] 1 + periodicAutocorrelation ![1, ω] 1 = -2
    rw [hshift]
    norm_num

/-- Two constant words of ones have combined autocorrelation $4$ at shift one. -/
@[category test, AMS 5 94]
theorem constant_pair_fails :
    ¬ IsTernaryLegendrePair (fun _ : Fin 2 => 1) (fun _ => 1) := by
  intro h
  have hs := h.2.2.2 1 (by decide)
  norm_num [periodicAutocorrelation, Fin.sum_univ_two] at hs

/-- Conjecture 10. Ternary Legendre pairs exist at every length $\ell\equiv -1\pmod 3$. -/
@[category research open, AMS 5 94]
theorem ternary_legendre_conjecture (ℓ : ℕ) (hℓ : ℓ % 3 = 2) :
    ∃ a b : Fin ℓ → ℂ, IsTernaryLegendrePair a b := by
  sorry

end Arxiv.«2611.31067»
