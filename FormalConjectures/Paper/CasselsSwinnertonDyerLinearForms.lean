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
# Cassels–Swinnerton-Dyer Conjecture on Products of Linear Forms

*References:*
* [CSD55] J. W. S. Cassels and H. P. F. Swinnerton-Dyer, *On the product of three homogeneous
  linear forms and indefinite ternary quadratic forms*, Phil. Trans. R. Soc. Lond. A **248**
  (1955), 73–96.
* [Mar97] G. A. Margulis, *Oppenheim conjecture*, in *Fields Medallists' Lectures*, World
  Scientific (1997), 272–327.
* [LW01] E. Lindenstrauss and B. Weiss, *On sets invariant under the action of the diagonal group*,
  Ergodic Theory Dynam. Systems **21** (2001), 1481–1500.

Let $L_1, \dots, L_n$ be $n \ge 3$ real homogeneous linear forms in $n$ variables with nonzero
determinant, represented by the rows of an invertible matrix $A \in \mathrm{GL}_n(\mathbb{R})$,
and consider the decomposable form $F(x) = \prod_{i=1}^n L_i(x)$.

Cassels and Swinnerton-Dyer (1955) conjectured for $n = 3$ (and Margulis generalized to all
$n \ge 3$) that unless $F$ is a real scalar multiple of a form with rational coefficients,
$$\inf_{x \in \mathbb{Z}^n \setminus \{0\}} |L_1(x) \cdots L_n(x)| = 0.$$
This conjecture is closely connected to the classification of bounded orbits of the full diagonal
subgroup on $\mathrm{SL}_n(\mathbb{R}) / \mathrm{SL}_n(\mathbb{Z})$ and implies Littlewood's
conjecture in Diophantine approximation. It remains open for every $n \ge 3$.
-/

@[expose] public section

namespace CasselsSwinnertonDyerLinearForms

/-- The product of the `n` real linear forms given by the rows of `A`:
`F(x) = ∏ i, (A *ᵥ x) i`. -/
def linearFormProduct {n : ℕ} (A : Matrix (Fin n) (Fin n) ℝ) (x : Fin n → ℝ) : ℝ :=
  ∏ i : Fin n, (A.mulVec x) i

/-- The decomposable form `linearFormProduct A` is **proportional to a rational form** if there
is a nonzero real scalar `c` such that `c⁻¹ · linearFormProduct A x ∈ ℚ` for every integer
vector `x : Fin n → ℤ`. Since `linearFormProduct A` is a homogeneous polynomial of degree `n`,
this is equivalent to being a real scalar multiple of a homogeneous polynomial with rational
coefficients. -/
def IsProportionalToRationalForm {n : ℕ} (A : Matrix (Fin n) (Fin n) ℝ) : Prop :=
  ∃ c : ℝ, c ≠ 0 ∧ ∀ x : Fin n → ℤ, ∃ q : ℚ,
    linearFormProduct A (fun i => (x i : ℝ)) = c * (q : ℝ)

/-- `linearFormProduct A` is homogeneous of degree `n`. -/
@[category API, AMS 11]
theorem linearFormProduct_smul {n : ℕ} (A : Matrix (Fin n) (Fin n) ℝ) (t : ℝ)
    (x : Fin n → ℝ) :
    linearFormProduct A (t • x) = t ^ n * linearFormProduct A x := by
  unfold linearFormProduct
  simp [Matrix.mulVec_smul, Finset.prod_mul_distrib]

/-- Scaling the matrix `A` by `c` scales `linearFormProduct A` by `c ^ n`. -/
@[category API, AMS 11]
theorem linearFormProduct_smul_matrix {n : ℕ} (A : Matrix (Fin n) (Fin n) ℝ) (c : ℝ)
    (x : Fin n → ℝ) :
    linearFormProduct (c • A) x = c ^ n * linearFormProduct A x := by
  unfold linearFormProduct
  simp [Matrix.smul_mulVec, Finset.prod_mul_distrib]

/-- Any matrix with rational entries yields a form proportional to a rational form. -/
@[category test, AMS 11]
theorem isProportionalToRationalForm_of_rat {n : ℕ} (B : Matrix (Fin n) (Fin n) ℚ) :
    IsProportionalToRationalForm (B.map (Rat.cast : ℚ → ℝ)) := by
  refine ⟨1, one_ne_zero, fun x => ?_⟩
  refine ⟨∏ i : Fin n, (B.mulVec (fun j => (x j : ℚ))) i, ?_⟩
  simp [linearFormProduct, Matrix.mulVec, dotProduct]

/-- For the `3 × 3` identity matrix, `linearFormProduct 1` vanishes on `(1, 0, 0)`. -/
@[category test, AMS 11]
theorem linearFormProduct_one_vanishes :
    linearFormProduct (1 : Matrix (Fin 3) (Fin 3) ℝ) ![1, 0, 0] = 0 := by
  simp [linearFormProduct, Fin.prod_univ_three]

/-- Sanity check illustrating the role of rational forms: the binary form
`(x + √2 y)(x - √2 y) = x² - 2y²` has nonzero determinant, is proportional to a rational form,
and satisfies `|F(x, y)| ≥ 1` on all nonzero integer vectors `(x, y) ∈ ℤ² \ {0}`. -/
@[category test, AMS 11]
theorem binary_norm_form_bounded_below :
    let A : Matrix (Fin 2) (Fin 2) ℝ := ![![1, Real.sqrt 2], ![1, -Real.sqrt 2]]
    A.det ≠ 0 ∧ IsProportionalToRationalForm A ∧
      ∀ x : Fin 2 → ℤ, x ≠ 0 →
        1 ≤ |linearFormProduct A (fun i => (x i : ℝ))| := by
  intro A
  have hval : ∀ x : Fin 2 → ℤ,
      linearFormProduct A (fun i => (x i : ℝ)) = ((x 0 ^ 2 - 2 * x 1 ^ 2 : ℤ) : ℝ) := by
    intro x
    have hsq : Real.sqrt 2 * Real.sqrt 2 = 2 := Real.mul_self_sqrt (by norm_num)
    simp only [A, linearFormProduct, Fin.prod_univ_two, Matrix.mulVec, dotProduct,
      Fin.sum_univ_two, Matrix.cons_val_zero, Matrix.cons_val_one,
      Int.cast_sub, Int.cast_pow, Int.cast_mul, Int.cast_ofNat]
    nlinarith
  refine ⟨?_, ?_, ?_⟩
  · rw [Matrix.det_fin_two]
    simp only [A, Matrix.cons_val_zero, Matrix.cons_val_one]
    have hpos : 0 < Real.sqrt 2 := Real.sqrt_pos.mpr (by norm_num)
    linarith
  · refine ⟨1, one_ne_zero, fun x => ⟨(x 0 ^ 2 - 2 * x 1 ^ 2 : ℤ), ?_⟩⟩
    rw [one_mul, hval x]
    norm_cast
  · intro x hx
    rw [hval x]
    have hne : x 0 ^ 2 - 2 * x 1 ^ 2 ≠ 0 := by
      intro h0
      have hsq : x 0 ^ 2 = 2 * x 1 ^ 2 := by linarith
      have hy0 : x 1 ≠ 0 := by
        intro hy
        rw [hy] at hsq
        have hx0 : x 0 = 0 := by nlinarith
        apply hx
        ext i
        fin_cases i <;> assumption
      have hrat : Real.sqrt 2 = ((x 0 : ℚ) / (x 1 : ℚ) : ℝ) := by
        have hsqR : ((x 0 : ℝ) / (x 1 : ℝ)) ^ 2 = 2 := by
          have hyR : (x 1 : ℝ) ≠ 0 := Int.cast_ne_zero.mpr hy0
          field_simp [hyR]
          linarith [show (x 0 : ℝ) ^ 2 = 2 * (x 1 : ℝ) ^ 2 by exact_mod_cast hsq]
        have hsq_eq : (Real.sqrt 2) ^ 2 = ((x 0 : ℝ) / (x 1 : ℝ)) ^ 2 := by
          rw [Real.sq_sqrt (by norm_num), hsqR]
        rcases sq_eq_sq_iff_eq_or_eq_neg.mp hsq_eq with h | h
        · push_cast; exact h
        · exfalso
          exact absurd (by
            have : Real.sqrt 2 = -((x 0 : ℚ) / (x 1 : ℚ) : ℝ) := by push_cast; exact h
            have hmem : Real.sqrt 2 ∈ Set.range (Rat.cast : ℚ → ℝ) :=
              ⟨-(x 0 / x 1 : ℚ), by push_cast; linarith⟩
            exact hmem) irrational_sqrt_two
      exact irrational_sqrt_two ⟨(x 0 : ℚ) / (x 1 : ℚ), by push_cast; exact hrat.symm⟩
    have habs : (1 : ℤ) ≤ |x 0 ^ 2 - 2 * x 1 ^ 2| := Int.one_le_abs hne
    exact_mod_cast habs

/--
**The Cassels–Swinnerton-Dyer Conjecture** ([CSD55]; [Mar97], Conjecture 3).

If $L_1, L_2, L_3$ are three real homogeneous linear forms in three variables with nonzero
determinant whose product $L_1 L_2 L_3$ is not proportional to a form with rational coefficients,
then
$$\inf_{x \in \mathbb{Z}^3 \setminus \{0\}} |L_1(x) L_2(x) L_3(x)| = 0.$$
-/
@[category research open, AMS 11 22 37]
theorem cassels_swinnerton_dyer_conjecture
    (A : Matrix (Fin 3) (Fin 3) ℝ) (hdet : A.det ≠ 0)
    (hnotrat : ¬ IsProportionalToRationalForm A) :
    ∀ ε > 0, ∃ x : Fin 3 → ℤ, x ≠ 0 ∧
      |linearFormProduct A (fun i => (x i : ℝ))| < ε := by
  sorry

/--
**Generalized Cassels–Swinnerton-Dyer / Margulis Conjecture** ([Mar97], Conjecture 3; [LW01]).

For every $n \ge 3$, if $L_1, \dots, L_n$ are $n$ real homogeneous linear forms in $n$ variables
with nonzero determinant whose product $L_1 \cdots L_n$ is not proportional to a form with rational
coefficients, then
$$\inf_{x \in \mathbb{Z}^n \setminus \{0\}} |L_1(x) \cdots L_n(x)| = 0.$$
-/
@[category research open, AMS 11 22 37]
theorem cassels_swinnerton_dyer_conjecture_general
    (n : ℕ) (hn : 3 ≤ n) (A : Matrix (Fin n) (Fin n) ℝ) (hdet : A.det ≠ 0)
    (hnotrat : ¬ IsProportionalToRationalForm A) :
    ∀ ε > 0, ∃ x : Fin n → ℤ, x ≠ 0 ∧
      |linearFormProduct A (fun i => (x i : ℝ))| < ε := by
  sorry

end CasselsSwinnertonDyerLinearForms
