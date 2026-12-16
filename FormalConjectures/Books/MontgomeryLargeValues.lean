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
# Montgomery's large values conjecture for Dirichlet polynomials

Given $N \ge 1$ and complex coefficients $(b_n)_{N < n \le 2N}$ with $\|b_n\| \le 1$, consider the
dyadic Dirichlet polynomial $D_N(t) = \sum_{N < n \le 2N} b_n n^{it}$ on a $1$-separated finite set
$W \subseteq [0, T]$. Montgomery [Mo94, p. 142, Conjecture 2] conjectures a bound on the sum of
squared values $\sum_{t \in W} \|D_N(t)\|^2$ over the sample points (see also [Mo71, Conjecture 9.2]).
Guth and Maynard [GM24, Conjecture 1.5] state the corresponding polynomial-height level-set counting
form: for every $\sigma \in (\frac{1}{2}, 1]$, exponent $K \ge 1$ with $1 \le T \le N^K$, and
$\varepsilon > 0$, if $\|D_N(t)\| \ge N^\sigma$ on $W$, then
$|W| = O_{\sigma, K, \varepsilon}(N^{2 - 2\sigma + \varepsilon})$ (on the restricted range
$T \le N^K$, a factor $T^\delta$ satisfies $T^\delta \le N^{K\delta}$, converting any $T^\delta$
loss into $N^\varepsilon$; imposing $T \le N^K$ avoids Bohr almost-periodicity for fixed $N$ as
$T \to \infty$). Montgomery's conjecture implies the Density Hypothesis for $\zeta(s)$.

Unconditionally, combining the Montgomery–Vaughan mean-value theorem with the Halász–Montgomery–
Huxley method yields $|W| \le C_\varepsilon T^\varepsilon (N^2 V^{-2} + T \min(N V^{-2}, N^4 V^{-6}))$
[Hu72]. In 2024, Guth and Maynard [GM24, Theorem 1.1] broke the $\sigma = \frac{3}{4}$ barrier,
bounding the largest singular value via a difference of traces ([GM24, Lemma 4.2]) to prove
$|W| \le C_\varepsilon T^\varepsilon (N^2 V^{-2} + N^{18/5} V^{-4} + T N^{12/5} V^{-4})$.

*References:*
- [Mo71] H. L. Montgomery, *Topics in Multiplicative Number Theory*, Lecture Notes in Mathematics
  **227**, Springer-Verlag, Berlin–New York, 1971, Chapter 9.
- [Mo94] H. L. Montgomery, *Ten Lectures on the Interface Between Analytic Number Theory and
  Harmonic Analysis*, CBMS Regional Conference Series in Mathematics **84**, American Mathematical
  Society, Providence, RI, 1994, p. 142, Conjecture 2.
- [Hu72] M. N. Huxley, *On the difference between consecutive primes*, Invent. Math. **15** (1972),
  164–170.
- [GM24] L. Guth and J. Maynard, *New large value estimates for Dirichlet polynomials*,
  [arXiv:2405.20552](https://arxiv.org/abs/2405.20552) (2024).
-/

@[expose] public section

namespace MontgomeryLargeValues

open scoped BigOperators

/-- Dyadic Dirichlet polynomial $D_N(t) = \sum_{N < n \le 2N} b_n n^{it}$. -/
noncomputable abbrev dyadicDirichletPoly (N : ℕ) (b : ℕ → ℂ) (t : ℝ) : ℂ :=
  ∑ n ∈ Finset.Ioc N (2 * N), b n * (n : ℂ) ^ ((t : ℂ) * Complex.I)

/-- Off-diagonal phase-difference hollow Gram kernel
$H_N(t_1, t_2) = \mathbf{1}_{t_1 \ne t_2} \sum_{N < n \le 2N} n^{i(t_2 - t_1)}$ from Halász's
method and [GM24, §4]. -/
noncomputable abbrev hollowGramKernel (N : ℕ) (t₁ t₂ : ℝ) : ℂ :=
  if t₁ = t₂ then 0 else
    ∑ n ∈ Finset.Ioc N (2 * N), (n : ℂ) ^ (((t₂ - t₁ : ℝ) : ℂ) * Complex.I)

/-- At $t = 0$, the unit-coefficient dyadic Dirichlet polynomial evaluates to $N$. -/
@[category test, AMS 11 30]
theorem dyadicDirichletPoly_ones_zero (N : ℕ) :
    dyadicDirichletPoly N (fun _ => 1) 0 = (N : ℂ) := by
  have h : 2 * N - N = N := by omega
  simp [dyadicDirichletPoly, Nat.card_Ioc, h]

/-- Halász dual $L^2$ identity: the frequency square $\sum_{N < n \le 2N} \|\sum_{t \in W} f(t) n^{it}\|^2$
splits into the diagonal energy $N \sum_{t \in W} \|f(t)\|^2$ plus the hollow Gram quadratic form. -/
@[category API, AMS 11 30]
theorem dual_l2_eq_diag_add_hollowGram {N : ℕ} (hN : 0 < N) (W : Finset ℝ) (f : ℝ → ℂ) :
    (∑ n ∈ Finset.Ioc N (2 * N),
        ‖∑ t ∈ W, f t * (n : ℂ) ^ ((t : ℂ) * Complex.I)‖ ^ 2) =
      (N : ℝ) * (∑ t ∈ W, ‖f t‖ ^ 2) +
        ∑ t₁ ∈ W, ∑ t₂ ∈ W, (star (f t₁) * f t₂ * hollowGramKernel N t₁ t₂).re := by
  have h := congrArg Complex.re (DirichletPolynomialLargeValues.hollow_gram_expand_complex N W f hN)
  simp only [Complex.ofReal_re, Complex.add_re, Complex.re_sum] at h
  exact h

/-- Quadratic-form bound in a fixed vector $h = H_N u$ inspired by [GM24, §4]: when
$2 N^2 < |W| V^2$ and $\|u\|_2 = 1$ witnesses
$|W| V^2 / N \le \sum_{N < n \le 2N} \|\sum_{t \in W} u(t) n^{it}\|^2$, the ratio
$|W|^3 V^6 / (4 N^3)$ is bounded by $\|A h\|_2^2 = \langle h, (N I + H_N) h \rangle$, where $A$ is
the dyadic phase map (whereas [GM24, Lemma 4.2] bounds the largest singular value using a difference
of traces). -/
@[category API, AMS 11 30]
theorem guth_maynard_cubic_gram_reduction {N : ℕ} (hN : 0 < N) {V : ℝ} (hV : 0 < V)
    (W : Finset ℝ) (u : ℝ → ℂ) (hDiag : 2 * (N : ℝ) ^ (2 : ℕ) < (W.card : ℝ) * V ^ 2)
    (huNorm : ∑ t ∈ W, ‖u t‖ ^ 2 = 1)
    (huL2 : (W.card : ℝ) * V ^ 2 / (N : ℝ) ≤
      ∑ n ∈ Finset.Ioc N (2 * N), ‖∑ t ∈ W, u t * (n : ℂ) ^ ((t : ℂ) * Complex.I)‖ ^ 2) :
    let h : ℝ → ℂ := fun t₁ => ∑ t₂ ∈ W, hollowGramKernel N t₁ t₂ * u t₂
    (W.card : ℝ) ^ (3 : ℕ) * V ^ (6 : ℕ) / (4 * (N : ℝ) ^ (3 : ℕ)) ≤
      (N : ℝ) * (∑ t₁ ∈ W, ‖h t₁‖ ^ 2) +
        ∑ t₁ ∈ W, ∑ t₂ ∈ W, (star (h t₁) * h t₂ * hollowGramKernel N t₁ t₂).re :=
  DirichletPolynomialLargeValues.centered_cubic_gram_bound N V W u hN hV hDiag huNorm huL2

/-- Discrete $(3, 3/2)$ mixed-moment large-values bridge: if $0 \le V \le u(t) w(t)^2$ holds across
all $t \in W$ (for instance when coupling a fourth-moment factor $u(t)^3$ with a sixth-power
mollified Dirichlet polynomial factor $w(t)^3$), then $(|W| V)^3 \le (\sum u^3)(\sum w^3)^2$. -/
@[category API, AMS 11 30]
theorem mixed_sixth_moment_large_values_bound (W : Finset ℝ) (u w : ℝ → ℝ) {V : ℝ}
    (hV : 0 ≤ V) (hu : ∀ t ∈ W, 0 ≤ u t) (hw : ∀ t ∈ W, 0 ≤ w t)
    (hlarge : ∀ t ∈ W, V ≤ u t * (w t) ^ 2) :
    ((W.card : ℝ) * V) ^ 3 ≤ (∑ t ∈ W, (u t) ^ 3) * (∑ t ∈ W, (w t) ^ 3) ^ 2 := by
  have hsum : (W.card : ℝ) * V ≤ ∑ t ∈ W, u t * (w t) ^ 2 := by
    calc
      (W.card : ℝ) * V = ∑ _t ∈ W, V := by rw [Finset.sum_const, nsmul_eq_mul]
      _ ≤ ∑ t ∈ W, u t * (w t) ^ 2 := Finset.sum_le_sum hlarge
  exact (pow_le_pow_left₀ (by positivity) hsum 3).trans
    (DirichletPolynomialLargeValues.cubic_holder_three_two W u w hu hw)

/-- **Montgomery's Large Values Conjecture** in the polynomial-height counting form of
[GM24, Conjecture 1.5] (whereas [Mo94, p. 142, Conjecture 2] bounds the sum of squared values
$\sum_{t \in W} \|D_N(t)\|^2$ over the sample points; on the restricted range $T \le N^K$,
$T^\delta \le N^{K\delta}$ converts a $T^\delta$ loss into $N^\varepsilon$): for every
$\sigma \in (\frac{1}{2}, 1]$, polynomial height exponent $K \ge 1$, and $\varepsilon > 0$, there
exists $C > 0$ such that for all $N \ge 1$, $1 \le T \le N^K$, complex coefficients
$\|b_n\| \le 1$, and $1$-separated $W \subseteq [0, T]$ satisfying $\|D_N(t)\| \ge N^\sigma$ on
$W$, one has $|W| \le C \, N^\varepsilon \, N^{2 - 2\sigma}$. -/
@[category research open, AMS 11 30]
theorem montgomery_large_values_conjecture (σ : ℝ) (hσ : 1 / 2 < σ) (hσ1 : σ ≤ 1)
    (K : ℕ) (hK : 1 ≤ K) (ε : ℝ) (hε : 0 < ε) :
    ∃ C : ℝ, 0 < C ∧
      ∀ (N : ℕ) (T : ℝ) (b : ℕ → ℂ) (W : Finset ℝ),
        1 ≤ N → 1 ≤ T → T ≤ (N : ℝ) ^ K →
        (∀ n ∈ Finset.Ioc N (2 * N), ‖b n‖ ≤ 1) →
        (∀ x ∈ W, ∀ y ∈ W, x ≠ y → 1 ≤ dist x y) →
        (∀ x ∈ W, 0 ≤ x ∧ x ≤ T) →
        (∀ t ∈ W, (N : ℝ) ^ σ ≤ ‖dyadicDirichletPoly N b t‖) →
        (W.card : ℝ) ≤ C * (N : ℝ) ^ ε * (N : ℝ) ^ (2 - 2 * σ) := by
  sorry

/-- **Halász–Montgomery–Huxley Large Values Bound** [Mo71; Hu72; GM24, eq. (1.1)]: for every
$\varepsilon > 0$, there exists $C > 0$ such that for any $N \ge 1$, $T \ge 2$, $V > 0$,
coefficients $\|b_n\| \le 1$, and $1$-separated $W \subseteq [0, T]$ with $\|D_N(t)\| \ge V$ on $W$,
$|W| \le C \, T^\varepsilon (N^2 V^{-2} + T \min(N V^{-2}, N^4 V^{-6}))$. -/
@[category research solved, AMS 11 30]
theorem halasz_montgomery_huxley_large_values (ε : ℝ) (hε : 0 < ε) :
    ∃ C : ℝ, 0 < C ∧
      ∀ (N : ℕ) (T V : ℝ) (b : ℕ → ℂ) (W : Finset ℝ),
        1 ≤ N → 2 ≤ T → 0 < V →
        (∀ n ∈ Finset.Ioc N (2 * N), ‖b n‖ ≤ 1) →
        (∀ x ∈ W, ∀ y ∈ W, x ≠ y → 1 ≤ dist x y) →
        (∀ x ∈ W, 0 ≤ x ∧ x ≤ T) →
        (∀ t ∈ W, V ≤ ‖dyadicDirichletPoly N b t‖) →
        (W.card : ℝ) ≤ C * T ^ ε *
          ((N : ℝ) ^ (2 : ℕ) * V ^ (-2 : ℝ) +
            T * min ((N : ℝ) * V ^ (-2 : ℝ)) ((N : ℝ) ^ (4 : ℕ) * V ^ (-6 : ℝ))) := by
  sorry

/-- **Guth–Maynard Large Values Theorem** [GM24, Theorem 1.1]: for every $\varepsilon > 0$, there
exists $C > 0$ such that for any $N \ge 1$, $T \ge 2$, $V > 0$, coefficients $\|b_n\| \le 1$, and
$1$-separated $W \subseteq [0, T]$ with $\|D_N(t)\| \ge V$ on $W$,
$|W| \le C \, T^\varepsilon (N^2 V^{-2} + N^{18/5} V^{-4} + T N^{12/5} V^{-4})$. -/
@[category research solved, AMS 11 30]
theorem guth_maynard_large_values (ε : ℝ) (hε : 0 < ε) :
    ∃ C : ℝ, 0 < C ∧
      ∀ (N : ℕ) (T V : ℝ) (b : ℕ → ℂ) (W : Finset ℝ),
        1 ≤ N → 2 ≤ T → 0 < V →
        (∀ n ∈ Finset.Ioc N (2 * N), ‖b n‖ ≤ 1) →
        (∀ x ∈ W, ∀ y ∈ W, x ≠ y → 1 ≤ dist x y) →
        (∀ x ∈ W, 0 ≤ x ∧ x ≤ T) →
        (∀ t ∈ W, V ≤ ‖dyadicDirichletPoly N b t‖) →
        (W.card : ℝ) ≤ C * T ^ ε *
          ((N : ℝ) ^ (2 : ℕ) * V ^ (-2 : ℝ) +
            (N : ℝ) ^ (18 / 5 : ℝ) * V ^ (-4 : ℝ) +
            T * (N : ℝ) ^ (12 / 5 : ℝ) * V ^ (-4 : ℝ)) := by
  sorry

end MontgomeryLargeValues
