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
# Minkowski's Conjecture on the Product of Inhomogeneous Linear Forms

In the geometry of numbers, **Minkowski's conjecture** [Mi07] asserts that for any $n$ linearly
independent real linear forms $L_1, dots, L_n$ in $n$ variables with determinant $det A 
eq 0$,
and any real shifts $v_1, dots, v_n in mathbb{R}$, there exists an integer point
$x in mathbb{Z}^n$ such that
$$prod_{i=1}^n |L_i(x) - v_i| le 2^{-n} |det A|.$$

The bound $2^{-n} |det A|$ is sharp, as shown by the identity matrix $A = I_n$ and the
half-integer shift $v = (1/2, dots, 1/2)$.

The conjecture was proved by Minkowski for $n = 2$, Remak [Re23] for $n = 3$, Dyson [Dy48] for
$n = 4$, Skubenko [Sk72] for $n = 5$, Hans-Gill, Raka, and Sehmi [HGRS09, HGRS11] for $n = 6, 7$,
and Kathuria and Raka [KR16, KR20] (building on Woods' conjecture and McMullen's theorem [McM05])
for $n = 8, 9, 10$. It remains open for all $n ge 11$.

*References:*
- [Mi07] H. Minkowski, *Diophantische Approximationen*, Teubner, Leipzig (1907).
- [Re23] R. Remak, *Verallgemeinerung eines Minkowskischen Satzes*, Math. Z. 17 (1923), 1–34;
  18 (1923), 173–200.
- [Dy48] F. J. Dyson, *On the product of four non-homogeneous linear forms*, Ann. of Math. (2)
  49 (1948), 82–109.
- [Sk72] B. F. Skubenko, *A proof of Minkowski's conjecture on the product of $n$ linear
  inhomogeneous forms in $n$ variables for $n le 5$*, Zap. Nauchn. Sem. LOMI 33 (1973), 6–36.
- [McM05] C. T. McMullen, *Minkowski's conjecture, well-rounded lattices and topological
  dimension*, J. Amer. Math. Soc. 18 (2005), 711–734.
- [HGRS09] R. J. Hans-Gill, M. Raka, and R. Sehmi, *On conjectures of Minkowski and Woods for
  $n = 7$*, J. Number Theory 129 (2009), 1011–1033.
- [KR16] L. Kathuria and M. Raka, *On conjectures of Minkowski and Woods for $n = 9$*, Proc.
  Indian Acad. Sci. (Math. Sci.) 126 (2016), 501–548.
  [arXiv:1410.5743](https://arxiv.org/abs/1410.5743)
- [KR20] L. Kathuria and M. Raka, *On conjectures of Minkowski and Woods for $n = 10$*,
  [arXiv:2009.09992](https://arxiv.org/abs/2009.09992).
-/

@[expose] public section

namespace MinkowskiInhomogeneous

/--
**Minkowski's conjecture on the product of inhomogeneous linear forms** [Mi07]:
For every dimension $n in mathbb{N}$, every invertible real $n 	imes n$ matrix $A$, and every
shift vector $v in mathbb{R}^n$, there exists $x in mathbb{Z}^n$ such that
$$prod_{i=1}^n |(Ax)_i - v_i| le 2^{-n} |det A|.$$
-/
@[category research open, AMS 11]
theorem minkowski_inhomogeneous_conjecture (n : ℕ) (A : Matrix (Fin n) (Fin n) ℝ)
    (hA : A.det ≠ 0) (v : Fin n → ℝ) :
    ∃ x : Fin n → ℤ,
      ∏ i : Fin n, |A.mulVec (fun j => (x j : ℝ)) i - v i| ≤ |A.det| / (2 : ℝ) ^ n := by
  sorry

/--
One-dimensional rounding lemma: for any nonzero real $a$ and any real $v$, there exists an
integer $x$ such that $|a x - v| le |a| / 2$.
-/
@[category API, AMS 11]
lemma exists_int_abs_mul_sub_le {a : ℝ} (ha : a ≠ 0) (v : ℝ) :
    ∃ x : ℤ, |a * (x : ℝ) - v| ≤ |a| / 2 := by
  refine ⟨round (v / a), ?_⟩
  have hround : |v / a - (round (v / a) : ℝ)| ≤ 1 / 2 := abs_sub_round (v / a)
  have hmul : |a| * |v / a - (round (v / a) : ℝ)| ≤ |a| * (1 / 2) :=
    mul_le_mul_of_nonneg_left hround (abs_nonneg a)
  have heq : a * (round (v / a) : ℝ) - v = -(a * (v / a - (round (v / a) : ℝ))) := by
    field_simp [ha]
    ring
  rw [heq, abs_neg, abs_mul]
  linarith

/--
Minkowski's conjecture holds trivially in dimension $n = 0$.
-/
@[category test, AMS 11]
theorem minkowski_inhomogeneous_zero (A : Matrix (Fin 0) (Fin 0) ℝ) (v : Fin 0 → ℝ) :
    ∃ x : Fin 0 → ℤ,
      ∏ i : Fin 0, |A.mulVec (fun j => (x j : ℝ)) i - v i| ≤ |A.det| / (2 : ℝ) ^ 0 := by
  refine ⟨Fin.elim0, ?_⟩
  simp

/--
Minkowski's conjecture holds in dimension $n = 1$.
-/
@[category test, AMS 11]
theorem minkowski_inhomogeneous_one (A : Matrix (Fin 1) (Fin 1) ℝ)
    (hA : A.det ≠ 0) (v : Fin 1 → ℝ) :
    ∃ x : Fin 1 → ℤ,
      ∏ i : Fin 1, |A.mulVec (fun j => (x j : ℝ)) i - v i| ≤ |A.det| / (2 : ℝ) ^ 1 := by
  have ha : A 0 0 ≠ 0 := by
    simpa [Matrix.det_fin_one] using hA
  obtain ⟨k, hk⟩ := exists_int_abs_mul_sub_le ha (v 0)
  refine ⟨fun _ => k, ?_⟩
  simpa [Matrix.det_fin_one, Matrix.mulVec, dotProduct] using hk

/--
Minkowski's conjecture holds in every dimension $n$ for invertible diagonal matrices.
-/
@[category test, AMS 11]
theorem minkowski_inhomogeneous_diagonal (n : ℕ) (d : Fin n → ℝ) (hd : ∀ i, d i ≠ 0)
    (v : Fin n → ℝ) :
    ∃ x : Fin n → ℤ,
      ∏ i : Fin n, |(Matrix.diagonal d).mulVec (fun j => (x j : ℝ)) i - v i| ≤
        |(Matrix.diagonal d).det| / (2 : ℝ) ^ n := by
  choose x hx using fun i => exists_int_abs_mul_sub_le (hd i) (v i)
  refine ⟨x, ?_⟩
  have hprod :
      ∏ i : Fin n, |d i * (x i : ℝ) - v i| ≤ ∏ i : Fin n, (|d i| / 2) := by
    gcongr with i _
    exact hx i
  simpa [Matrix.mulVec_diagonal, Matrix.det_diagonal, Finset.abs_prod, Finset.prod_div_distrib]
    using hprod

/--
The constant $2^{-n}$ in Minkowski's conjecture is sharp: for $A = I_n$ and
$v = (1/2, dots, 1/2)$, every integer vector $x in mathbb{Z}^n$ satisfies
$prod_{i=1}^n |x_i - 1/2| ge 2^{-n}$.
-/
@[category test, AMS 11]
theorem minkowski_inhomogeneous_sharp (n : ℕ) (x : Fin n → ℤ) :
    |(1 : Matrix (Fin n) (Fin n) ℝ).det| / (2 : ℝ) ^ n ≤
      ∏ i : Fin n, |(1 : Matrix (Fin n) (Fin n) ℝ).mulVec (fun j => (x j : ℝ)) i - (1 / 2 : ℝ)| := by
  have hfactor : ∀ i : Fin n, (1 / 2 : ℝ) ≤ |(x i : ℝ) - 1 / 2| := by
    intro i
    have hint : (1 : ℝ) ≤ |(2 * (x i : ℤ) - 1 : ℤ)| := by
      have hne : (2 * x i - 1 : ℤ) ≠ 0 := by omega
      have hpos : (1 : ℤ) ≤ |2 * x i - 1| := Int.one_le_abs hne
      exact_mod_cast hpos
    have hcast : ((|2 * (x i : ℤ) - 1| : ℤ) : ℝ) = 2 * |(x i : ℝ) - 1 / 2| := by
      push_cast
      rw [show (2 : ℝ) * (x i : ℝ) - 1 = 2 * ((x i : ℝ) - 1 / 2) by ring, abs_mul,
        abs_of_pos (by norm_num : (0 : ℝ) < 2)]
    linarith
  have hprod : ∏ _i : Fin n, (1 / 2 : ℝ) ≤ ∏ i : Fin n, |(x i : ℝ) - 1 / 2| := by
    gcongr with i _
    exact hfactor i
  simpa [Matrix.det_one, Matrix.one_mulVec, one_div, inv_pow] using hprod

end MinkowskiInhomogeneous
