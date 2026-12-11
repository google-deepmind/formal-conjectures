/-
Copyright 2025 The Formal Conjectures Authors.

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
# Hilbert's 17th problem

Let $f(x_1, \dots, x_n)$ be a multivariable polynomial with real coefficients that takes only
nonnegative values for all real inputs.
Hilbert's 17th problem asks whether there exist rational functions $g_1, \dots, g_m$ such that
$f = g_1^2 + g_2^2 + \cdots + g_m^2$. Resolved affirmatively by Artin in 1927.
*References:*
- [Wikipedia](https://en.wikipedia.org/wiki/Hilbert%27s_seventeenth_problem)
- Motzkin, "The arithmetic-geometric inequality". In Shisha, Oved (ed.). Inequalities. Academic Press. pp. 205–224.
-/

@[expose] public section

open Real MvPolynomial

namespace Hilbert17

/--
Hilbert's 17th problem: every non-negative multivariate polynomial is a sum of
squares of rational functions.
-/
@[category research solved, AMS 12]
theorem hilbert_17th_problem {n : ℕ} (hn : 0 < n) (f : MvPolynomial (Fin n) ℝ)
    (h : ∀ x : Fin n → ℝ, 0 ≤ f.eval x) :
    ∃ (m : ℕ) (g : Fin m → MvRatFunc (Fin n) ℝ), algebraMap _ _ f = ∑ i, (g i) ^ 2 := by
  sorry

/--
The statement is false in general if we restrict to polynomials. The polynomial (by Motzkin)
$f(x, y) = x^4 y^2 + x^2 y^4 - 3 x^2 y^2 + 1$ takes only nonnegative values but cannot be
written as a sum of squares of polynomials.
-/
noncomputable def f : MvPolynomial (Fin 2) ℝ :=
  X 0 ^ 4 * X 1 ^ 2 + X 0 ^ 2 * X 1 ^ 4 - 3 * X 0 ^ 2 * X 1 ^ 2 + 1

-- Proof taken from `motzkin_polynomial_nonneg` in mathlib
/-- The Motzkin polynomial is non-negative everywhere. -/
@[category textbook, AMS 12]
theorem f_nonneg : ∀ x y : ℝ, 0 ≤ f.eval ![x, y] := by
  intro x y
  simp only [Nat.succ_eq_add_one, Nat.reduceAdd, f, Fin.isValue, map_add, map_sub, map_mul, map_pow,
    eval_X, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_fin_one, eval_ofNat, map_one]
  by_cases hx : x = 0
  · simp [hx]
  have h : 0 < (x ^ 2 + y ^ 2) ^ 2 := by positivity
  refine nonneg_of_mul_nonneg_left ?_ h
  have H : 0 ≤ (x ^ 3 * y + x * y ^ 3 - 2 * x * y) ^ 2 * (1 + x ^ 2 + y ^ 2)
    + (x ^ 2 - y ^ 2) ^ 2 := by positivity
  linear_combination H

/-- The Motzkin polynomial cannot be written as a sum of squares of polynomials. -/
@[category textbook, AMS 12]
theorem f_not_sum_of_squares :
    ¬∃ (n : ℕ) (hn : 0 < n) (S : Fin n → MvPolynomial (Fin 2) ℝ), f = ∑ i, S i ^ 2 := by
  sorry

/--
For the polynomial version, Hilbert showed that every nonnegative homogeneous polynomial in
$n$ variables of degree $2d$ can be written as a sum of squares of polynomials if and only if
- $n = 1$
- $n = 2$
- $d = 1$
- $(n, d) = (3, 2)$.
-/
def Hilbert17thProblemHomogenousPoly (n d : ℕ) : Prop :=
  ∀ f : MvPolynomial (Fin n) ℝ, f.IsHomogeneous (2 * d) →
    (∀ x : Fin n → ℝ, 0 ≤ f.eval x) →
      ∃ (m : ℕ) (g : Fin m → MvPolynomial (Fin n) ℝ), f = ∑ i, (g i) ^ 2

@[category test, AMS 12]
theorem Hilbert17thProblemHomogenousPoly_zero_left (d : ℕ) :
    Hilbert17thProblemHomogenousPoly 0 d := by
  refine fun f hf hf₀ ↦ ⟨1, fun _ ↦ C √(f.coeff 0), ?_⟩
  have hfd := hf.totalDegree
  rw [f.eq_C_of_isEmpty] at hf₀ ⊢
  rw [Finset.sum_congr rfl fun _ _ ↦ (map_pow _ _ _).symm, Real.sq_sqrt <| by simpa using hf₀]
  simp

@[category test, AMS 12]
theorem Hilbert17thProblemHomogenousPoly_zero_right (n : ℕ) :
    Hilbert17thProblemHomogenousPoly n 0 := by
  intro f hf hf₀
  rcases eq_or_ne f 0 with (rfl | hf_zero); · exact ⟨0, 0, by simp⟩
  have hfd := f.totalDegree_eq_zero_iff_eq_C.1 <| by simpa using hf.totalDegree hf_zero
  use 1, fun _ ↦ C √(f.coeff 0)
  rw [Finset.sum_congr rfl fun _ _ ↦ (map_pow _ _ _).symm, Real.sq_sqrt <| by
    simpa [constantCoeff] using hf₀ 0]
  simpa using hfd

section Quadratics

open Matrix
open scoped MatrixOrder

/-- A degree-two exponent consists of two unit exponents, possibly at the same index. -/
@[category API, AMS 12]
private lemma degree_two_exponent {ι : Type*} (s : ι →₀ ℕ)
    (hs : s.sum (fun _ a => a) = 2) :
    ∃ i j, s = Finsupp.single i 1 + Finsupp.single j 1 := by
  classical
  have hne : s ≠ 0 := by rintro rfl; simp at hs
  obtain ⟨i, hi⟩ := Finsupp.support_nonempty_iff.mpr hne
  have hle : Finsupp.single i 1 ≤ s := by
    intro j
    by_cases h : j = i
    · subst j
      simpa using Nat.one_le_iff_ne_zero.mpr (Finsupp.mem_support_iff.mp hi)
    · simp [Finsupp.single_eq_of_ne h]
  let t := s - Finsupp.single i 1
  have he : t + Finsupp.single i 1 = s := tsub_add_cancel_of_le hle
  have ht : t.sum (fun _ a => a) = 1 := by
    rw [← he, Finsupp.sum_add_index' (fun _ => rfl) (fun _ _ _ => rfl),
      Finsupp.sum_single_index (by rfl)] at hs
    omega
  obtain ⟨j, hj⟩ := (Finsupp.sum_eq_one_iff t).mp ht
  exact ⟨j, i, by rw [← he, hj]⟩

/-- Every homogeneous real quadratic polynomial admits a symmetric matrix representation. -/
@[category API, AMS 12]
lemma exists_symmetric_matrix_of_homogeneous_two {n : ℕ} (f : MvPolynomial (Fin n) ℝ)
    (hf : f.IsHomogeneous 2) :
    ∃ A : Matrix (Fin n) (Fin n) ℝ, A.IsHermitian ∧
      ∀ x, f.eval x = x ⬝ᵥ (A *ᵥ x) := by
  classical
  have hmono : ∀ s ∈ f.support, ∃ A : Matrix (Fin n) (Fin n) ℝ,
      A.IsHermitian ∧ ∀ x, (monomial s (f.coeff s)).eval x = x ⬝ᵥ (A *ᵥ x) := by
    intro s hs
    obtain ⟨i, j, he⟩ := degree_two_exponent s (by
      simpa [Finsupp.weight, Finsupp.linearCombination_apply] using hf (mem_support_iff.mp hs))
    let c := f.coeff s / 2
    refine ⟨Matrix.single i j c + Matrix.single j i c, ?_, ?_⟩
    · rw [IsHermitian, conjTranspose_eq_transpose_of_trivial, transpose_add,
        transpose_single, transpose_single, add_comm]
    · intro x
      rw [eval_monomial]
      have hprod : s.prod (fun k a => x k ^ a) = x i * x j := by
        rw [he, Finsupp.prod_add_index' (fun _ => pow_zero _) (fun _ _ _ => pow_add ..)]
        simp
      rw [hprod,
        add_mulVec, dotProduct_add, single_mulVec_eq, single_mulVec_eq,
        dotProduct_smul, dotProduct_smul, dotProduct_single, dotProduct_single]
      simp [c]; ring
  choose A hA he using hmono
  let B := fun s => if h : s ∈ f.support then A s h else 0
  refine ⟨∑ s ∈ f.support, B s, ?_, fun x => ?_⟩
  · rw [IsHermitian, conjTranspose_sum]
    exact Finset.sum_congr rfl fun s hs => by simpa only [B, dif_pos hs, IsHermitian] using hA s hs
  · conv_lhs => rw [f.as_sum]
    simp only [map_sum, sum_mulVec, dotProduct_sum]
    exact Finset.sum_congr rfl fun s hs => by simpa only [B, dif_pos hs] using he s hs x

/-- A positive semidefinite matrix representation produces a polynomial sum of squares. -/
@[category API, AMS 12]
lemma sum_squares_of_gram {n : ℕ} {f : MvPolynomial (Fin n) ℝ}
    (A : Matrix (Fin n) (Fin n) ℝ) (hA : A.PosSemidef)
    (he : ∀ x, f.eval x = x ⬝ᵥ (A *ᵥ x)) :
    ∃ (g : Fin n → MvPolynomial (Fin n) ℝ), f = ∑ i, (g i) ^ 2 := by
  obtain ⟨B, hB⟩ := CStarAlgebra.nonneg_iff_eq_star_mul_self.mp hA.nonneg
  refine ⟨fun i => ∑ j, C (B i j) * X j, MvPolynomial.funext fun x => ?_⟩
  rw [he, hB, ← mulVec_mulVec, dotProduct_mulVec, star_eq_conjTranspose,
    conjTranspose_eq_transpose_of_trivial, vecMul_transpose]
  simp only [map_sum, map_mul, eval_C, eval_X, dotProduct, mulVec, pow_two]

/-- A nonnegative homogeneous quadratic over the reals is a sum of polynomial squares. -/
@[category textbook, AMS 12]
theorem Hilbert17thProblemHomogenousPoly_degree_two (n : ℕ) :
    Hilbert17thProblemHomogenousPoly n 1 := by
  intro f hf hnonneg
  obtain ⟨A, hA, he⟩ := exists_symmetric_matrix_of_homogeneous_two f (by simpa using hf)
  have hpos : A.PosSemidef := posSemidef_iff_dotProduct_mulVec.mpr
    ⟨hA, fun x => by simpa only [star_trivial, ← he x] using hnonneg x⟩
  obtain ⟨g, hg⟩ := sum_squares_of_gram A hpos he
  exact ⟨n, g, hg⟩

end Quadratics

/--
Hilbert's 17th problem for homogeneous polynomials: characterization of dimensions and degrees
where non-negative polynomials are sums of squares of polynomials.
-/
@[category research solved, AMS 12]
theorem hilbert_17th_problem_poly {n d : ℕ} (hn : 0 < n) (hd : 0 < d) :
    Hilbert17thProblemHomogenousPoly n d ↔ n = 1 ∨ n = 2 ∨ d = 1 ∨ n = 3 ∧ d = 2 := by
  sorry

end Hilbert17
