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
public import FormalConjectures.Wikipedia.ButsonHadamardMatrix

/-!
# Circulant Butson Hadamard matrices

A circulant Butson Hadamard matrix of order $n$ has entries among the complex $h$th roots
of unity and mutually orthogonal rows, each obtained by cyclically shifting the preceding
row. Do Duc conjectures that such matrices exist exactly when $n\mid h^2$ and $4\mid h$
whenever $n\equiv 2\pmod 4$.

*Reference:* T. Do Duc,
[Necessary Conditions for the Existence of Group-Invariant Butson Hadamard Matrices
and a New Family of Perfect Arrays](https://arxiv.org/abs/1903.07334), Conjecture 3.1.
-/

@[expose] public section

namespace Arxiv.«1903.07334»

open ButsonHadamardMatrix

/-- The inequalities $\nu_p(h)\ge\lceil\nu_p(n)/2\rceil$ for all $p\mid n$ are equivalent
to $n\mid h^2$. Orders congruent to two modulo four require an additional factor of two. -/
def Admissible (n h : ℕ) : Prop :=
  n ∣ h ^ 2 ∧ (n % 4 = 2 → 4 ∣ h)

/-- Simultaneous cyclic translation of the row and column indices preserves each entry. -/
@[category API, AMS 5 15]
theorem circulant_shift {n : ℕ} [NeZero n] (v : Fin n → ℂ) (i j s : Fin n) :
    Matrix.circulant v (i + s) (j + s) = Matrix.circulant v i j := by
  simp

/-- At order one the single entry $1$ works for every positive $h$. -/
@[category test, AMS 5 15]
theorem order_one (h : ℕ) (hh : 0 < h) :
    IsButsonHadamard h (Matrix.circulant (fun _ : Fin 1 => (1 : ℂ))) := by
  refine ⟨hh, fun _ _ => one_pow h, ?_⟩
  ext i j
  fin_cases i
  fin_cases j
  simp [Matrix.mul_apply, Matrix.conjTranspose_apply]

/-- The generator $(1,i)$ gives a circulant matrix of order two over fourth roots of unity. -/
@[category test, AMS 5 15]
theorem order_two_fourth_roots :
    IsButsonHadamard 4 (Matrix.circulant ![1, Complex.I]) := by
  refine ⟨by decide, ?_, ?_⟩
  · intro i j
    have hroot : ∀ k : Fin 2, ![1, Complex.I] k ^ 4 = 1 := by
      intro k
      fin_cases k
      · exact one_pow 4
      · exact Complex.I_pow_four
    exact hroot (i - j)
  · ext i j
    fin_cases i <;> fin_cases j <;>
      norm_num [Matrix.mul_apply, Matrix.conjTranspose_apply, Fin.sum_univ_two,
        Fin.sub_def, Fin.neg_def]

/-- At order two, $h=2$ satisfies the divisibility test alone and $h=4$ satisfies both tests. -/
@[category test, AMS 5 15]
theorem order_two_conditions : 2 ∣ (2 : ℕ) ^ 2 ∧ ¬ Admissible 2 2 ∧ Admissible 2 4 := by
  unfold Admissible
  decide

/-- The two rows of a circulant sign matrix of order two cannot be orthogonal. -/
@[category test, AMS 5 15]
theorem order_two_signs_impossible (v : Fin 2 → ℂ) :
    ¬ IsButsonHadamard 2 (Matrix.circulant v) := by
  intro h
  have h0 : v 0 ^ 2 = 1 := h.2.1 0 0
  have h1 : v 1 ^ 2 = 1 := h.2.1 1 0
  have hrow : v 0 * star (v 1) + v 1 * star (v 0) = 0 := by
    have h01 := congr_fun (congr_fun h.2.2 0) 1
    have hneg : (-1 : Fin 2) = 1 := by decide
    simpa [Matrix.mul_apply, Fin.sum_univ_two, Matrix.conjTranspose_apply, hneg] using h01
  rcases sq_eq_one_iff.mp h0 with ha | ha <;>
    rcases sq_eq_one_iff.mp h1 with hb | hb <;> norm_num [ha, hb] at hrow

/-- Conjecture 3.1. For positive $n,h$, a circulant Butson Hadamard matrix of order $n$
over the $h$th roots of unity exists if and only if the two divisibility conditions hold. -/
@[category research open, AMS 5 15]
theorem circulant_butson_conjecture (n h : ℕ) (hn : 0 < n) (hh : 0 < h) :
    (∃ v : Fin n → ℂ, IsButsonHadamard h (Matrix.circulant v)) ↔ Admissible n h := by
  sorry

end Arxiv.«1903.07334»
