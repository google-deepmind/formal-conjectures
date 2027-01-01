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
# Saff–Varga Width Conjecture

*References:*
- E. B. Saff and R. S. Varga, *Zero-free parabolic regions for sequences of polynomials*,
  SIAM Journal on Mathematical Analysis 7 (1976), 344–357.
- E. B. Saff and R. S. Varga, *On the zeros and poles of Padé approximants to $e^z$. III*,
  Numerische Mathematik 30 (1978), 241–266.
- A. Edrei, E. B. Saff, and R. S. Varga, *Zeros of Sections of Power Series*,
  Lecture Notes in Mathematics 1002, Springer-Verlag (1983).
- A. R. Vargas, *Scaling Limits for Partial Sums of Power Series*, PhD thesis, Dalhousie University
  (2016), [arXiv:1610.03387](https://arxiv.org/abs/1610.03387).

For an entire function $f(z) = \sum_{k=0}^{\infty} a_k z^k$ of positive finite order $\lambda$,
let $p_n(z) = \sum_{k=0}^{n} a_k z^k$ be its $n$-th Maclaurin partial sum. For constants
$K > 0$, $x_0 > 0$, and $\theta \in \mathbb{R}$, consider the rotated parabolic region
$$
  S_\theta(\tau; K, x_0) = e^{i\theta} \left\{ x + i y \in \mathbb{C} :
    x \ge x_0,\ |y| \le K x^{1 - \tau / 2} \right\}.
$$
The Saff–Varga Width Conjecture asserts that whenever $0 < \tau < \lambda$, there exists an
infinite set $M \subseteq \mathbb{N}_{>0}$ of indices with non-identically-zero partial sums
such that no region $S_\theta(\tau; K, x_0)$ is devoid of all zeros of $\{p_m : m \in M\}$.
-/

@[expose] public section

namespace SaffVargaWidthConjecture

/-- The $n$-th Maclaurin partial sum $\sum_{k=0}^{n} \frac{f^{(k)}(0)}{k!} z^k$ of $f$. -/
noncomputable def maclaurinPartialSum (f : ℂ → ℂ) (n : ℕ) (z : ℂ) : ℂ :=
  ∑ k ∈ Finset.range (n + 1), Complex.coeff f k * z ^ k

/-- The rotated parabolic region
$S_\theta(\tau; K, x_0) = e^{i\theta} \{w \in \mathbb{C} : x_0 \le \operatorname{Re} w,\
|\operatorname{Im} w| \le K (\operatorname{Re} w)^{1 - \tau/2}\}$. -/
def parabolicRegion (θ τ K x₀ : ℝ) : Set ℂ :=
  {z : ℂ | ∃ w : ℂ, x₀ ≤ w.re ∧ |w.im| ≤ K * w.re ^ (1 - τ / 2) ∧
    z = Complex.exp (Complex.I * θ) * w}

/-- An entire function $f$ has finite positive order $\lambda$ if
$\limsup_{r \to \infty} \frac{\log \log \max_{|z| \le r} |f(z)|}{\log r} = \lambda$,
equivalently: for every $\varepsilon > 0$, $|f(z)| \le \exp(|z|^{\lambda + \varepsilon})$ for all
sufficiently large $|z|$, and $|f(z)| \ge \exp(|z|^{\lambda - \varepsilon})$ for arbitrarily
large $|z|$. -/
def HasOrder (f : ℂ → ℂ) (lam : ℝ) : Prop :=
  (∀ ε > 0, ∃ R > 0, ∀ z : ℂ, R ≤ ‖z‖ → ‖f z‖ ≤ Real.exp (‖z‖ ^ (lam + ε))) ∧
  (∀ ε > 0, ∀ R > 0, ∃ z : ℂ, R ≤ ‖z‖ ∧ Real.exp (‖z‖ ^ (lam - ε)) ≤ ‖f z‖)

/-- **Saff–Varga Width Conjecture.**

Let $f : \mathbb{C} \to \mathbb{C}$ be an entire function of positive finite order $\lambda$, and
let $0 < \tau < \lambda$. Then there exists an infinite set $M \subseteq \mathbb{N}_{>0}$ of
positive indices such that $p_m$ is not identically zero for every $m \in M$, and for every
rotation angle $\theta \in \mathbb{R}$ and every $K > 0$, $x_0 > 0$, some partial sum
$p_m$ ($m \in M$) has a zero in the parabolic region $S_\theta(\tau; K, x_0)$. -/
@[category research open, AMS 30]
theorem saff_varga_width_conjecture
    (f : ℂ → ℂ) (hf : Differentiable ℂ f)
    (lam : ℝ) (hlam : 0 < lam) (hord : HasOrder f lam)
    (τ : ℝ) (hτ0 : 0 < τ) (hτ : τ < lam) :
    ∃ M : Set ℕ, M.Infinite ∧
      (∀ m ∈ M, 0 < m ∧ maclaurinPartialSum f m ≠ 0) ∧
      ∀ (θ K x₀ : ℝ), 0 < K → 0 < x₀ →
        ∃ m ∈ M, ∃ z ∈ parabolicRegion θ τ K x₀, maclaurinPartialSum f m z = 0 := by
  sorry

/-- Sanity check: the $0$-th Maclaurin partial sum is the constant $f(0)$. -/
@[category test, AMS 30]
theorem maclaurinPartialSum_zero (f : ℂ → ℂ) (z : ℂ) :
    maclaurinPartialSum f 0 z = f 0 := by
  simp [maclaurinPartialSum, Complex.coeff]

/-- Sanity check: the $n$-th Maclaurin partial sum of $\exp$ is
$\sum_{k=0}^{n} \frac{z^k}{k!}$. -/
@[category test, AMS 30]
theorem maclaurinPartialSum_exp (n : ℕ) (z : ℂ) :
    maclaurinPartialSum Complex.exp n z =
      ∑ k ∈ Finset.range (n + 1), z ^ k / (k.factorial : ℂ) := by
  unfold maclaurinPartialSum Complex.coeff
  have hderiv : ∀ m : ℕ, iteratedDeriv m Complex.exp = Complex.exp := by
    intro m
    induction m with
    | zero => rfl
    | succ m ih => rw [iteratedDeriv_succ, ih, Complex.deriv_exp]
  refine Finset.sum_congr rfl fun k _ => ?_
  rw [hderiv k, Complex.exp_zero, div_mul_eq_mul_div, one_mul]

/-- Sanity check: at rotation angle $\theta = 0$, membership in `parabolicRegion` reduces to
the defining inequalities on $\operatorname{Re} z$ and $\operatorname{Im} z$. -/
@[category test, AMS 30]
theorem mem_parabolicRegion_zero_iff (τ K x₀ : ℝ) (z : ℂ) :
    z ∈ parabolicRegion 0 τ K x₀ ↔ x₀ ≤ z.re ∧ |z.im| ≤ K * z.re ^ (1 - τ / 2) := by
  simp [parabolicRegion]

/-- Sanity check: enlarging the width constant $K$ enlarges the parabolic region. -/
@[category test, AMS 30]
theorem parabolicRegion_mono_K {θ τ K₁ K₂ x₀ : ℝ} (hK : K₁ ≤ K₂) (hx₀ : 0 < x₀) :
    parabolicRegion θ τ K₁ x₀ ⊆ parabolicRegion θ τ K₂ x₀ := by
  rintro z ⟨w, hw_re, hw_im, rfl⟩
  refine ⟨w, hw_re, le_trans hw_im ?_, rfl⟩
  exact mul_le_mul_of_nonneg_right hK (Real.rpow_nonneg (le_trans hx₀.le hw_re) _)

/-- Sanity check: the exponential function $\exp(z)$ has order $1$. -/
@[category test, AMS 30]
theorem hasOrder_exp : HasOrder Complex.exp 1 := by
  constructor
  · intro ε hε
    refine ⟨1, one_pos, fun z hz => ?_⟩
    rw [Complex.norm_exp]
    apply Real.exp_le_exp.mpr
    calc
      z.re ≤ ‖z‖ := Complex.re_le_norm z
      _ = ‖z‖ ^ (1 : ℝ) := (Real.rpow_one ‖z‖).symm
      _ ≤ ‖z‖ ^ (1 + ε) := Real.rpow_le_rpow_of_exponent_le hz (by linarith)
  · intro ε hε R _
    let r : ℝ := max R 1
    have hr1 : 1 ≤ r := le_max_right R 1
    have hr0 : 0 ≤ r := le_trans zero_le_one hr1
    refine ⟨(r : ℂ), ?_, ?_⟩
    · simp only [Complex.norm_real, Real.norm_of_nonneg hr0]
      exact le_max_left R 1
    · rw [Complex.norm_exp, Complex.ofReal_re, Complex.norm_real, Real.norm_of_nonneg hr0]
      apply Real.exp_le_exp.mpr
      calc
        r ^ (1 - ε) ≤ r ^ (1 : ℝ) := Real.rpow_le_rpow_of_exponent_le hr1 (by linarith)
        _ = r := Real.rpow_one r

end SaffVargaWidthConjecture
