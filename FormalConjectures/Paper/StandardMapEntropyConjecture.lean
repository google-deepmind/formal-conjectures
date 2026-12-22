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
# Sinai's Positive Metric Entropy Conjecture for the Standard Map

The Chirikov–Taylor standard map with coupling parameter $k \in \mathbb{R}$ is the area-preserving
diffeomorphism of the two-torus $\mathbb{T}^2 = (\mathbb{R}/\mathbb{Z})^2$ lifted to
$\mathbb{R}^2$ by
$$f_k(x, y) = (x + y + k \sin(2\pi x),\; y + k \sin(2\pi x)).$$

By Oseledets' multiplicative ergodic theorem and Pesin's entropy formula, the metric
(Kolmogorov–Sinai) entropy of $f_k$ with respect to Lebesgue measure on $\mathbb{T}^2$ equals
the integral of the top Lyapunov exponent
$$\lambda_+(k, x, y) = \limsup_{n \to \infty} \frac{1}{n} \log \|Df_k^n(x, y)\|,$$
and is therefore strictly positive if and only if the set of points in $[0, 1)^2$ with positive
upper Lyapunov exponent has positive two-dimensional Lebesgue measure.

Sinai's conjecture asserts that for every coupling parameter $k > 0$, the standard map $f_k$ has
positive metric entropy (equivalently, positive upper Lyapunov exponent on a set of positive
Lebesgue measure). For $k = 0$ the map is an integrable shear with zero Lyapunov exponent
everywhere. The conjecture remains open for general $k > 0$ (an unrefereed September 2026 preprint
claims positive metric entropy for sufficiently large $k$).

*References:*
- [Sin94] Ya. G. Sinai, *Topics in Ergodic Theory*, Princeton Mathematical Series **44**,
  Princeton University Press, 1994.
- [Dua94] P. Duarte, *Plenty of elliptic islands for the standard family of area preserving maps*,
  Ann. Inst. H. Poincaré Anal. Non Linéaire **11** (1994), no. 4, 359–409.
- [BXY17] A. Blumenthal, J. Xue, and L.-S. Young, *Lyapunov exponents for random perturbations of
  some area-preserving maps including the standard map*, Ann. of Math. **185** (2017), no. 1,
  285–310.
-/

@[expose] public section

namespace StandardMapEntropy

open MeasureTheory Matrix

/-- The lift of the Chirikov–Taylor standard map with coupling parameter $k \in \mathbb{R}$ to
$\mathbb{R}^2$:
$$f_k(x, y) = (x + y + k \sin(2\pi x),\; y + k \sin(2\pi x)).$$ -/
noncomputable def standardMap (k : ℝ) (p : ℝ × ℝ) : ℝ × ℝ :=
  (p.1 + p.2 + k * Real.sin (2 * Real.pi * p.1), p.2 + k * Real.sin (2 * Real.pi * p.1))

/-- The Jacobian matrix $Df_k(x, y) \in M_2(\mathbb{R})$ of the standard map, which depends only
on the first coordinate $x$. -/
noncomputable def standardMapDeriv (k x : ℝ) : Matrix (Fin 2) (Fin 2) ℝ :=
  !![1 + 2 * Real.pi * k * Real.cos (2 * Real.pi * x), 1;
     2 * Real.pi * k * Real.cos (2 * Real.pi * x), 1]

/-- The derivative cocycle $M_n(k, x, y) = D(f_k^n)(x, y)$ along the forward orbit of $(x, y)$
under the standard map $f_k$. -/
noncomputable def cocycle (k x y : ℝ) : ℕ → Matrix (Fin 2) (Fin 2) ℝ
  | 0 => 1
  | n + 1 => standardMapDeriv k ((standardMap k)^[n] (x, y)).1 * cocycle k x y n

/-- The squared Frobenius norm $\|A\|_F^2 = \sum_{i, j} A_{i, j}^2$ of a $2 \times 2$ real
matrix. -/
def frobNormSq (A : Matrix (Fin 2) (Fin 2) ℝ) : ℝ :=
  (A 0 0) ^ 2 + (A 0 1) ^ 2 + (A 1 0) ^ 2 + (A 1 1) ^ 2

/-- The Frobenius norm $\|A\|_F = \sqrt{\sum_{i, j} A_{i, j}^2}$ of a $2 \times 2$ real
matrix. -/
noncomputable def frobNorm (A : Matrix (Fin 2) (Fin 2) ℝ) : ℝ :=
  Real.sqrt (frobNormSq A)

/-- The orbit starting at $(x, y)$ under the standard map $f_k$ has strictly positive upper
Lyapunov exponent, i.e., $\limsup_{n \to \infty} \frac{1}{n} \log \|D(f_k^n)(x, y)\|_F > 0$. -/
def HasPositiveLyapunovExponent (k x y : ℝ) : Prop :=
  ∃ c : ℝ, 0 < c ∧ ∀ N : ℕ, ∃ n : ℕ, N ≤ n ∧ 0 < n ∧
    c ≤ (1 / (n : ℝ)) * Real.log (frobNorm (cocycle k x y n))

/-- The Jacobian matrix $Df_k(x)$ is $1$-periodic in $x$, so it descends cleanly to the
$2$-torus $\mathbb{T}^2 = (\mathbb{R}/\mathbb{Z})^2$. -/
@[category test, AMS 37]
theorem standardMapDeriv_periodic (k x : ℝ) :
    standardMapDeriv k (x + 1) = standardMapDeriv k x := by
  have hcos : Real.cos (2 * Real.pi * (x + 1)) = Real.cos (2 * Real.pi * x) := by
    rw [mul_add, mul_one, Real.cos_add_two_pi]
  simp [standardMapDeriv, hcos]

/-- The standard map is area-preserving: $\det(Df_k(x)) = 1$ for all $k, x \in \mathbb{R}$. -/
@[category API, AMS 37]
theorem det_standardMapDeriv (k x : ℝ) : (standardMapDeriv k x).det = 1 := by
  simp [standardMapDeriv, Matrix.det_fin_two]

/-- The derivative cocycle takes values in $\mathrm{SL}_2(\mathbb{R})$:
$\det(D(f_k^n)(x, y)) = 1$ for all $n \in \mathbb{N}$. -/
@[category test, AMS 37]
theorem det_cocycle (k x y : ℝ) (n : ℕ) : (cocycle k x y n).det = 1 := by
  induction n with
  | zero => simp [cocycle]
  | succ n ih =>
    rw [cocycle, Matrix.det_mul, det_standardMapDeriv, ih, one_mul]

/-- Every matrix $A \in \mathrm{SL}_2(\mathbb{R})$ satisfies $\|A\|_F^2 \ge 2$. -/
@[category API, AMS 37]
theorem frobNormSq_ge_two_of_det_eq_one {A : Matrix (Fin 2) (Fin 2) ℝ} (hA : A.det = 1) :
    2 ≤ frobNormSq A := by
  rw [Matrix.det_fin_two] at hA
  unfold frobNormSq
  nlinarith [sq_nonneg (A 0 0 - A 1 1), sq_nonneg (A 0 1 + A 1 0)]

/-- At zero coupling ($k = 0$), the standard map is the integrable shear $(x, y) \mapsto (x + y, y)$
whose $n$-step derivative cocycle is $\begin{pmatrix} 1 & n \\ 0 & 1 \end{pmatrix}$. -/
@[category test, AMS 37]
theorem cocycle_zero_coupling (x y : ℝ) (n : ℕ) :
    cocycle 0 x y n = !![1, (n : ℝ); 0, 1] := by
  induction n with
  | zero =>
    ext i j
    fin_cases i <;> fin_cases j <;> simp [cocycle]
  | succ n ih =>
    rw [cocycle, ih]
    ext i j
    fin_cases i <;> fin_cases j <;>
      simp [standardMapDeriv, Matrix.mul_apply, Fin.sum_univ_two]

/-- At zero coupling ($k = 0$), no point $(x, y) \in \mathbb{R}^2$ has a positive upper Lyapunov
exponent, confirming that the hypothesis $k > 0$ in Sinai's conjecture is necessary. -/
@[category test, AMS 37]
theorem not_hasPositiveLyapunovExponent_zero (x y : ℝ) :
    ¬ HasPositiveLyapunovExponent 0 x y := by
  rintro ⟨c, hc, h⟩
  obtain ⟨N, hN⟩ := exists_nat_gt (8 / c ^ 2)
  obtain ⟨n, hNn, hn_pos, hle⟩ := h (max N 1)
  have hn_ge1 : (1 : ℝ) ≤ n := by exact_mod_cast (le_trans (le_max_right N 1) hNn)
  have hn_gt : 8 / c ^ 2 < (n : ℝ) :=
    lt_of_lt_of_le hN (by exact_mod_cast le_trans (le_max_left N 1) hNn)
  have hfn : frobNorm (cocycle 0 x y n) = Real.sqrt (2 + (n : ℝ) ^ 2) := by
    rw [cocycle_zero_coupling, frobNorm, frobNormSq]
    norm_num
    ring_nf
  have hsq_le : 2 + (n : ℝ) ^ 2 ≤ (2 * (n : ℝ)) ^ 2 := by nlinarith
  have hfn_le : frobNorm (cocycle 0 x y n) ≤ 2 * (n : ℝ) := by
    rw [hfn]
    calc Real.sqrt (2 + (n : ℝ) ^ 2)
        ≤ Real.sqrt ((2 * (n : ℝ)) ^ 2) := Real.sqrt_le_sqrt hsq_le
      _ = 2 * (n : ℝ) := Real.sqrt_sq (by positivity)
  have hfn_pos : 0 < frobNorm (cocycle 0 x y n) := by
    rw [hfn]; positivity
  have hlog_le : Real.log (frobNorm (cocycle 0 x y n)) ≤ 2 * Real.sqrt (2 * (n : ℝ)) := by
    have h1 : Real.log (frobNorm (cocycle 0 x y n)) ≤ Real.log (2 * (n : ℝ)) :=
      Real.log_le_log hfn_pos hfn_le
    have h2 : Real.log (2 * (n : ℝ)) = 2 * Real.log (Real.sqrt (2 * (n : ℝ))) := by
      have hsq : Real.sqrt (2 * (n : ℝ)) ^ 2 = 2 * (n : ℝ) := Real.sq_sqrt (by positivity)
      conv_lhs => rw [← hsq, Real.log_pow]
      ring
    have h3 : Real.log (Real.sqrt (2 * (n : ℝ))) ≤ Real.sqrt (2 * (n : ℝ)) - 1 :=
      Real.log_le_sub_one_of_pos (by positivity)
    linarith
  have hc_le : c ≤ 2 * Real.sqrt (2 * (n : ℝ)) / (n : ℝ) := by
    have hn_pos' : (0 : ℝ) < n := by positivity
    calc c ≤ (1 / (n : ℝ)) * Real.log (frobNorm (cocycle 0 x y n)) := hle
      _ ≤ (1 / (n : ℝ)) * (2 * Real.sqrt (2 * (n : ℝ))) := by
          apply mul_le_mul_of_nonneg_left hlog_le (by positivity)
      _ = 2 * Real.sqrt (2 * (n : ℝ)) / (n : ℝ) := by ring
  have hsq : c ^ 2 ≤ 8 / (n : ℝ) := by
    have hn_pos' : (0 : ℝ) < n := by positivity
    have hmul : c * (n : ℝ) ≤ 2 * Real.sqrt (2 * (n : ℝ)) :=
      (le_div_iff₀ hn_pos').mp hc_le
    have hsq1 : (c * (n : ℝ)) ^ 2 ≤ (2 * Real.sqrt (2 * (n : ℝ))) ^ 2 :=
      pow_le_pow_left₀ (by positivity) hmul 2
    rw [mul_pow, mul_pow, Real.sq_sqrt (by positivity)] at hsq1
    rw [le_div_iff₀ hn_pos']
    nlinarith
  have hlt : 8 / (n : ℝ) < c ^ 2 := by
    rw [div_lt_iff₀ (by positivity : (0 : ℝ) < n)]
    have := (div_lt_iff₀ (by positivity : (0 : ℝ) < c ^ 2)).mp hn_gt
    linarith
  linarith

/--
**Sinai's Positive Metric Entropy Conjecture for the Standard Map:**
For every coupling parameter $k > 0$, the set of points $(x, y) \in [0, 1)^2$ at which the
Chirikov–Taylor standard map $f_k$ has strictly positive upper Lyapunov exponent has positive
two-dimensional Lebesgue measure (equivalently, $f_k$ has positive metric entropy).
-/
@[category research open, AMS 37]
theorem standard_map_positive_entropy {k : ℝ} (hk : 0 < k) :
    0 < volume { p : ℝ × ℝ | p.1 ∈ Set.Ico 0 1 ∧ p.2 ∈ Set.Ico 0 1 ∧
      HasPositiveLyapunovExponent k p.1 p.2 } := by
  sorry

end StandardMapEntropy
