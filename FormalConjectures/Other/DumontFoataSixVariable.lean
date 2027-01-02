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
# Six-variable Dumont–Foata polynomials: Hankel total positivity and the threshold cube

The six-variable Dumont–Foata polynomials $\Gamma_{k+1}(x, \bar x, y, \bar y, z, \bar z)$ refine
the Genocchi numbers $1, 3, 17, 155, 2073, \dots$. Following Josuat-Vergès [JV10] and Gessel–Zeng
[GZ22], they are the moments $m_k$ of a Jacobi continued fraction (J-fraction), equivalently
weighted counts of Motzkin paths with up-step weight $1$, level-step weights $b_n$, and down-step
weights $\lambda_n$.

This file formalises two open problems from [Da26] (Section 10 in v7, formerly Section 8 in v6):
Conjecture 8.1 on coefficientwise Hankel-total positivity in the spectral variables $(a, b, c, e)$,
and the threshold-cube question on whether $R_k = m_k / m_{k-1}^2$ is decreasing in each of the
six variables on $[t^*, 1]^6$ for all $k \ge 3$.

*References:*
- [Da26] J. W. Davis, *A monotonicity property of the six-variable Dumont–Foata polynomials:
  certificates, proofs and computations*, preprint v7, Zenodo (2026),
  [Zenodo 24900864](https://zenodo.org/records/24900864) (concept DOI `10.5281/zenodo.23827461`),
  Conjecture 8.1 and Section 10 (Section 8 in v6).
- [Da26b] J. W. Davis, *Monotonicity thresholds for the six-variable Dumont–Foata ratios*,
  unrefereed preprint, Zenodo (2026),
  [Zenodo 24423914](https://zenodo.org/records/24423914).
- [Da26c] J. W. Davis, *The four faces of the Dumont–Foata cube: the first failure lies below the
  corner threshold for every $k$*, unrefereed preprint, Zenodo (2026),
  [Zenodo 24845525](https://zenodo.org/records/24845525).
- [GZ22] I. M. Gessel and J. Zeng, *Moments of orthogonal polynomials and exponential generating
  functions*, Ramanujan J. 61 (2023), no. 2, 675–700,
  [arXiv:2107.00255](https://arxiv.org/abs/2107.00255).
- [JV10] M. Josuat-Vergès, *Generalized Dumont–Foata polynomials and alternative tableaux*,
  Sém. Lothar. Combin. 64 (2010), Article B64b,
  [SLC B64b](https://www.mat.univie.ac.at/~slc/wpapers/s64josuat.html).
- [PSZ23] M. Pétréolle, A. D. Sokal and B.-X. Zhu, *Lattice paths and branched continued fractions*,
  Mem. Amer. Math. Soc. 291 (2023), no. 1450,
  [arXiv:1807.03271](https://arxiv.org/abs/1807.03271).
-/

@[expose] public section

namespace DumontFoataSixVariable

open MvPolynomial

/-- Weighted Motzkin paths. `walk b lam k h` is the total weight of all paths of length `k`
from height `0` to height `h` that never go below `0`, where an up step has weight `1`, a level
step at height `n` has weight `b n`, and a down step from height `n` has weight `lam n`. -/
def walk {R : Type*} [CommRing R] (b lam : ℕ → R) : ℕ → ℕ → R
  | 0, h => if h = 0 then 1 else 0
  | k + 1, h =>
      (if h = 0 then 0 else walk b lam k (h - 1)) + walk b lam k h * b h +
        walk b lam k (h + 1) * lam (h + 1)

/-- The moments $m_k$ of the Jacobi continued fraction with coefficients `b`, `lam`:
the total weight of Motzkin paths of length `k` from height `0` to height `0`. -/
def moment {R : Type*} [CommRing R] (b lam : ℕ → R) (k : ℕ) : R :=
  walk b lam k 0

/-- The empty path has weight $1$. -/
@[category API, AMS 5]
theorem moment_zero {R : Type*} [CommRing R] (b lam : ℕ → R) : moment b lam 0 = 1 := by
  simp [moment, walk]

/-- The only path of length $1$ from $0$ to $0$ is one level step at height $0$. -/
@[category API, AMS 5]
theorem moment_one {R : Type*} [CommRing R] (b lam : ℕ → R) : moment b lam 1 = b 0 := by
  simp [moment, walk]

/-- Paths of length $2$ from $0$ to $0$ are two level steps or an up step followed by a down
step. -/
@[category API, AMS 5]
theorem moment_two {R : Type*} [CommRing R] (b lam : ℕ → R) :
    moment b lam 2 = b 0 ^ 2 + lam 1 := by
  simp [moment, walk, sq]

/-- The leading $2 \times 2$ Hankel determinant of a Jacobi continued fraction equals
$\lambda_1$. -/
@[category test, AMS 5 15]
theorem hankel_two_by_two {R : Type*} [CommRing R] (b lam : ℕ → R) :
    Matrix.det (Matrix.of fun i j : Fin 2 => moment b lam (i.val + j.val)) = lam 1 := by
  simp [Matrix.det_fin_two, moment_zero, moment_one, moment_two, sq]

/- ## Conjecture 8.1: coefficientwise Hankel-total positivity in the spectral variables -/

/-- The level-step weight $b_n$ in the spectral variables $a = X_0$, $b = X_1$, $c = X_2$,
$e = X_3$: $b_n = 2n^2 + (2(a + b + c) - 1)n + ab + bc + ca + e$. -/
noncomputable def bSpec (n : ℕ) : MvPolynomial (Fin 4) ℤ :=
  let N : MvPolynomial (Fin 4) ℤ := n
  2 * N ^ 2 + (2 * (X 0 + X 1 + X 2) - 1) * N + (X 0 * X 1 + X 1 * X 2 + X 2 * X 0 + X 3)

/-- The down-step weight $\lambda_n$ in the spectral variables:
$\lambda_n = n (n + a + b - 1)(n + a + c - 1)(n + b + c - 1)$. -/
noncomputable def lamSpec (n : ℕ) : MvPolynomial (Fin 4) ℤ :=
  let N : MvPolynomial (Fin 4) ℤ := n
  N * (N + X 0 + X 1 - 1) * (N + X 0 + X 2 - 1) * (N + X 1 + X 2 - 1)

/-- At $a = b = c = 1$, $e = 0$, the moments `moment bSpec lamSpec k` specialise to the Genocchi
numbers $1, 3, 17, 155, \dots$. -/
@[category test, AMS 5]
theorem genocchi_specialization :
    MvPolynomial.eval ![1, 1, 1, 0] (moment bSpec lamSpec 0) = 1 ∧
      MvPolynomial.eval ![1, 1, 1, 0] (moment bSpec lamSpec 1) = 3 ∧
      MvPolynomial.eval ![1, 1, 1, 0] (moment bSpec lamSpec 2) = 17 ∧
      MvPolynomial.eval ![1, 1, 1, 0] (moment bSpec lamSpec 3) = 155 := by
  refine ⟨?_, ?_, ?_, ?_⟩ <;>
    simp [moment, walk, bSpec, lamSpec, Matrix.cons_val_zero, Matrix.cons_val_one]

/-- Under $X = a + b$, $Y = a + c$, $Z = b + c$, $\delta = ab + bc + ca + e$, the moments
`moment bSpec lamSpec k` are the six-variable Dumont–Foata polynomials $\Gamma_{k+1}$
(Josuat-Vergès [JV10], Gessel–Zeng [GZ22]); at $a = b = c = 1$, $e = 0$ they are the Genocchi
numbers. In the original variables the Hankel matrix is *not* coefficientwise totally positive
([Da26], Section 10).

**Conjecture 8.1 of [Da26].** The Hankel matrix $(m_{i+j})_{i,j \ge 0}$ is coefficientwise totally
positive in $(a, b, c, e)$: every minor indexed by strictly increasing row indices $r$ and column
indices $c$ is a polynomial in $a, b, c, e$ with nonnegative integer coefficients.

[Da26] reports exact evidence: all Hankel minors up to size $3$ and all of size $4$, and all
contiguous minors $D(i, j)$ of the tridiagonal production matrix with $j \le 26$ (and with
$j \le 38$ at $e = 0$); the conjecture is proved on the planes $\delta = XY + f$ and their cyclic
versions (Proposition 8.2), and remains kept as a conjecture pending independent expert review. -/
@[category research open, AMS 5 15]
theorem conjecture_8_1 (k : ℕ) (r c : Fin k → ℕ) (hr : StrictMono r) (hc : StrictMono c)
    (μ : Fin 4 →₀ ℕ) :
    0 ≤ (Matrix.det (Matrix.of fun i j => moment bSpec lamSpec (r i + c j))).coeff μ := by
  sorry

/- ## The threshold cube -/

/-- Points of $\mathbb{R}^6$ represent $(x, \bar x, y, \bar y, z, \bar z)$ in this order.
$X = x + \bar z$. -/
def bigX (p : Fin 6 → ℝ) : ℝ := p 0 + p 5

/-- $Y = \bar x + y$. -/
def bigY (p : Fin 6 → ℝ) : ℝ := p 1 + p 2

/-- $Z = \bar y + z$. -/
def bigZ (p : Fin 6 → ℝ) : ℝ := p 3 + p 4

/-- $\delta = x \bar y + y \bar z + z \bar x$. -/
def delta (p : Fin 6 → ℝ) : ℝ := p 0 * p 3 + p 2 * p 5 + p 4 * p 1

/-- $b_n = 2n^2 + (X + Y + Z - 1) n + \delta$ at a real point $p \in \mathbb{R}^6$. -/
def bReal (p : Fin 6 → ℝ) (n : ℕ) : ℝ :=
  2 * (n : ℝ) ^ 2 + (bigX p + bigY p + bigZ p - 1) * (n : ℝ) + delta p

/-- $\lambda_n = n (n + X - 1)(n + Y - 1)(n + Z - 1)$ at a real point $p \in \mathbb{R}^6$. -/
def lamReal (p : Fin 6 → ℝ) (n : ℕ) : ℝ :=
  (n : ℝ) * ((n : ℝ) + bigX p - 1) * ((n : ℝ) + bigY p - 1) * ((n : ℝ) + bigZ p - 1)

/-- The ratio $R_k = m_k / m_{k-1}^2$ of consecutive six-variable Dumont–Foata polynomials. -/
noncomputable def ratio (k : ℕ) (p : Fin 6 → ℝ) : ℝ :=
  moment (bReal p) (lamReal p) k / moment (bReal p) (lamReal p) (k - 1) ^ 2

/-- The cube $[t, 1]^6$. -/
def cube (t : ℝ) : Set (Fin 6 → ℝ) := {p | ∀ i, t ≤ p i ∧ p i ≤ 1}

/-- `f` is decreasing in each of the six coordinates separately on $[t, 1]^6$. -/
def AntitoneInEachCoord (f : (Fin 6 → ℝ) → ℝ) (t : ℝ) : Prop :=
  ∀ p ∈ cube t, ∀ i : Fin 6, ∀ s s' : ℝ, t ≤ s → s ≤ s' → s' ≤ 1 →
    f (Function.update p i s') ≤ f (Function.update p i s)

/-- The polynomial whose root $t^* \approx 0.212467$ in $(0, 1/2)$ is the exact lower limit for
$k = 3$. -/
def tStarPoly (t : ℝ) : ℝ :=
  16 * t ^ 9 + 40 * t ^ 8 + 152 * t ^ 7 + 196 * t ^ 6 + 244 * t ^ 5 + 178 * t ^ 4 +
    134 * t ^ 3 + 54 * t ^ 2 - t - 4

/-- At the all-ones corner $(1, 1, 1, 1, 1, 1)$, $R_3 = 155 / 289$. -/
@[category test, AMS 5 26]
theorem ratio_three_ones : ratio 3 (fun _ => 1) = 155 / 289 := by
  norm_num [ratio, moment, walk, bReal, lamReal, bigX, bigY, bigZ, delta]

/-- `tStarPoly` has a root in $(0, 1/2)$, so the quantification in `threshold_cube` is
non-vacuous. -/
@[category test, AMS 26]
theorem exists_root_tStarPoly : ∃ t : ℝ, 0 < t ∧ t < 1 / 2 ∧ tStarPoly t = 0 := by
  have hcont : ContinuousOn tStarPoly (Set.Icc 0 (1 / 2)) := by
    unfold tStarPoly
    fun_prop
  have h0 : tStarPoly 0 < 0 := by norm_num [tStarPoly]
  have h1 : 0 < tStarPoly (1 / 2) := by norm_num [tStarPoly]
  have hmem : (0 : ℝ) ∈ Set.Ioo (tStarPoly 0) (tStarPoly (1 / 2)) := ⟨h0, h1⟩
  obtain ⟨t, ht, hroot⟩ := intermediate_value_Ioo (by norm_num : (0 : ℝ) ≤ 1 / 2) hcont hmem
  exact ⟨t, ht.1, ht.2, hroot⟩

/-- Monotonicity fails at $k = 2$ on $[1/2, 1]^6$: at $(1/2, 1, 1, 1/2, 1, 1)$, $R_2$ increases
from $17/9$ to $49/25$ as $x$ increases from $1/2$ to $1$ ([Da26], Section 4). -/
@[category test, AMS 5 26]
theorem not_antitoneInEachCoord_ratio_two : ¬ AntitoneInEachCoord (ratio 2) (1 / 2) := by
  intro h
  let p : Fin 6 → ℝ := ![1 / 2, 1, 1, 1 / 2, 1, 1]
  have hp : p ∈ cube (1 / 2) := by
    intro i
    fin_cases i <;> norm_num [p]
  have hle := h p hp 0 (1 / 2) 1 (by norm_num) (by norm_num) (by norm_num)
  norm_num [ratio, moment, walk, bReal, lamReal, bigX, bigY, bigZ, delta, p,
    Function.update] at hle

/-- **The threshold cube ([Da26], Section 10).** For $k = 3$, $R_3$ fails to be decreasing on
$[t, 1]^6$ for every $t < t^*$, where $t^* \approx 0.212467$ is the root of `tStarPoly` in
$(0, 1/2)$. Is $k = 3$ the binding case, i.e., is every $R_k$, $k \ge 3$, decreasing in each of
the six variables on $[t^*, 1]^6$?

This remains open: the unrefereed follow-up preprint [Da26b] reports whole-cube threshold
certificates only for $k = 3, \dots, 9$ and explicitly leaves whole-cube monotonicity away from
the faces open for $k \ge 10$, while [Da26c] treats only the $63$ corner patterns $\{t, 1\}^6$
rather than interior points of $[t^*, 1]^6$ (and neither preprint has been independently
refereed). -/
@[category research open, question, AMS 5 26]
theorem threshold_cube :
    ∀ t : ℝ, 0 < t → t < 1 / 2 → tStarPoly t = 0 →
      ∀ k ≥ 3, AntitoneInEachCoord (ratio k) t := by
  sorry

end DumontFoataSixVariable
