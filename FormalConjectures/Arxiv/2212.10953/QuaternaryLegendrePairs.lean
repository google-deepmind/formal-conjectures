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
# Quaternary Legendre pairs

Two words over $\{1,-1,i,-i\}$ form a quaternary Legendre pair if their periodic
autocorrelations sum to $-2$ at each nonzero cyclic shift. Kotsireas and Winterhof
conjecture that such a pair exists at every positive even length.

*References:*
- I. S. Kotsireas and A. Winterhof,
  [Quaternary Legendre Pairs](https://arxiv.org/abs/2212.10953), pp. 1–3.
- J. Jedwab and T. Pender,
  [Two Constructions of Quaternary Legendre Pairs of Even Length](https://arxiv.org/abs/2408.08472),
  Conjecture 1.
-/

@[expose] public section

namespace Arxiv.«2212.10953»

open scoped ComplexConjugate

/-- Each entry is one of the four fourth roots of unity. -/
def IsQuaternary {ℓ : ℕ} (a : Fin ℓ → ℂ) : Prop :=
  ∀ j, a j = 1 ∨ a j = -1 ∨ a j = Complex.I ∨ a j = -Complex.I

/-- Periodic autocorrelation with the shifted entry conjugated. -/
noncomputable def periodicAutocorrelation {ℓ : ℕ} (a : Fin ℓ → ℂ) (s : Fin ℓ) : ℂ :=
  ∑ j : Fin ℓ, a j * conj (a (j + s))

/-- Equation (1) extended to all nonzero shifts as on page 2 of Kotsireas and Winterhof. -/
def IsQuaternaryLegendrePair {ℓ : ℕ} (a b : Fin ℓ → ℂ) : Prop :=
  0 < ℓ ∧ IsQuaternary a ∧ IsQuaternary b ∧
    ∀ s : Fin ℓ, s.val ≠ 0 →
      periodicAutocorrelation a s + periodicAutocorrelation b s = -2

/-- A shift by one wraps the last entry back to the first. -/
@[category test, AMS 5 94]
theorem autocorrelation_three (a b c : ℂ) :
    periodicAutocorrelation ![a, b, c] 1 = a * conj b + b * conj c + c * conj a := by
  rw [periodicAutocorrelation, Fin.sum_univ_three]
  rfl

/-- Empty words are excluded even though they have no nonzero shifts. -/
@[category test, AMS 5 94]
theorem empty_pair_fails (a b : Fin 0 → ℂ) : ¬ IsQuaternaryLegendrePair a b :=
  fun h => (lt_irrefl 0) h.1

/-- The length-two example of Kotsireas and Winterhof has correlations $-2$ and $0$. -/
@[category test, AMS 5 94]
theorem pair_length_two : IsQuaternaryLegendrePair ![1, -1] ![1, Complex.I] := by
  refine ⟨by decide, ?_, ?_, ?_⟩
  · intro j
    fin_cases j
    · exact Or.inl rfl
    · exact Or.inr (Or.inl rfl)
  · intro j
    fin_cases j
    · exact Or.inl rfl
    · exact Or.inr (Or.inr (Or.inl rfl))
  · intro s hs
    fin_cases s
    · exact (hs rfl).elim
    · rw [periodicAutocorrelation, periodicAutocorrelation, Fin.sum_univ_two, Fin.sum_univ_two]
      change 1 * conj (-1 : ℂ) + -1 * conj (1 : ℂ) +
        (1 * conj Complex.I + Complex.I * conj 1) = -2
      norm_num

/-- Two constant words of ones have combined autocorrelation $4$ at shift one. -/
@[category test, AMS 5 94]
theorem constant_pair_fails :
    ¬ IsQuaternaryLegendrePair (fun _ : Fin 2 => 1) (fun _ => 1) := by
  intro h
  have hs := h.2.2.2 1 (by decide)
  norm_num [periodicAutocorrelation, Fin.sum_univ_two] at hs

/-- Kotsireas and Winterhof conjecture that every positive even length admits a
quaternary Legendre pair. See also Conjecture 1 of Jedwab and Pender. -/
@[category research open, AMS 5 94]
theorem quaternary_legendre_conjecture (N : ℕ) (hN : 1 ≤ N) :
    ∃ a b : Fin (2 * N) → ℂ, IsQuaternaryLegendrePair a b := by
  sorry

end Arxiv.«2212.10953»
