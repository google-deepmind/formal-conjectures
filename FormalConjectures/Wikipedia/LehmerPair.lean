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
# Lehmer pairs of zeros of the Riemann zeta function

A *Lehmer pair* is a pair of zeros of the Riemann zeta function $\zeta$ that are unusually close
together. The notion is named after Derrick Henry Lehmer, who discovered the close pair of zeros
$\tfrac12 + i\,7005.06266\dots$ and $\tfrac12 + i\,7005.10056\dots$.

Following [Tao's formulation](https://terrytao.wordpress.com/2018/01/20/lehmer-pairs-and-gue/),
assume the Riemann hypothesis and that all nontrivial zeros of $\zeta$ are simple, so that the
nontrivial zeros in the upper half-plane are $\tfrac12 + i\gamma$ with positive real ordinates
$0 < \gamma_1 < \gamma_2 < \dots$. A pair of adjacent positive ordinates $\gamma_n < \gamma_{n+1}$
is a *Lehmer pair* (for a fixed constant $C > 5/4$) if
$$\frac{1}{(\gamma_n - \gamma_{n+1})^2} \ge C \sum_{m \notin \{n, n+1\}}
  \left(\frac{1}{(\gamma_m - \gamma_n)^2} + \frac{1}{(\gamma_m - \gamma_{n+1})^2}\right),$$
where the sum runs over all other positive ordinates $\gamma_m > 0$ of zeros $\tfrac12 + i\gamma_m$
of $\zeta$. The specific value of $C$ is not important; any constant larger than $5/4$ works for the
known applications. It is an open question whether there are infinitely many Lehmer pairs.

*References:*
- [Wikipedia, Lehmer pair](https://en.wikipedia.org/wiki/Lehmer_pair)
- T. Tao, [Lehmer pairs and GUE](https://terrytao.wordpress.com/2018/01/20/lehmer-pairs-and-gue/),
  What's new, 20 January 2018.
- G. Csordas, W. Smith and R. S. Varga, *Lehmer pairs of zeros, the de Bruijn-Newman constant
  $\Lambda$, and the Riemann hypothesis*, Constr. Approx. 10 (1994), 107–129.
-/

@[expose] public section

namespace LehmerPair

/-- A positive real number $\gamma > 0$ is a positive zero ordinate of $\zeta$ on the critical
line if $\zeta(\tfrac12 + i\gamma) = 0$. -/
def IsPositiveZeroOrdinate (γ : ℝ) : Prop :=
  0 < γ ∧ riemannZeta (1 / 2 + γ * Complex.I) = 0

/-- The sum $\sum_{m \notin \{n, n+1\}} \left(\frac{1}{(\gamma_m - \gamma)^2} +
\frac{1}{(\gamma_m - \delta)^2}\right)$ over all positive zero ordinates $\gamma_m > 0$ of
$\zeta(\tfrac12 + it) = 0$ distinct from $\gamma$ and $\delta$. -/
noncomputable def lehmerSum (γ δ : ℝ) : ℝ :=
  ∑' t : {t : ℝ // IsPositiveZeroOrdinate t ∧ t ≠ γ ∧ t ≠ δ},
    (1 / ((t : ℝ) - γ) ^ 2 + 1 / ((t : ℝ) - δ) ^ 2)

/--
Positive ordinates $0 < \gamma < \delta$ form a *Lehmer pair* (with constant $C$) if both are
positive zero ordinates of $\zeta$ on the critical line, no positive zero ordinate lies strictly
between them (they are adjacent), and
$$\frac{1}{(\gamma - \delta)^2} \ge C \sum_{\gamma_m \notin \{\gamma, \delta\}}
  \left(\frac{1}{(\gamma_m - \gamma)^2} +
  \frac{1}{(\gamma_m - \delta)^2}\right).$$
-/
def IsLehmerPair (C γ δ : ℝ) : Prop :=
  IsPositiveZeroOrdinate γ ∧
  IsPositiveZeroOrdinate δ ∧
  γ < δ ∧
  (∀ t : ℝ, IsPositiveZeroOrdinate t → ¬ (γ < t ∧ t < δ)) ∧
  C * lehmerSum γ δ ≤ 1 / (γ - δ) ^ 2

/--
**Are there infinitely many Lehmer pairs?** Assuming the Riemann hypothesis and simplicity of all
nontrivial zeros of $\zeta$ (following Tao), for a fixed constant $C > 5/4$, are there infinitely
many pairs of adjacent positive ordinates of zeros of $\zeta$ forming a Lehmer pair with
constant $C$?
-/
@[category research open, question, AMS 11 30]
theorem infinite_lehmer_pairs (hRH : RiemannHypothesis)
    (hSimple : ∀ s : ℂ, riemannZeta s = 0 → (¬∃ n : ℕ, s = -2 * (n + 1)) → s ≠ 1 →
      deriv riemannZeta s ≠ 0)
    (C : ℝ) (hC : 5 / 4 < C) :
    {p : ℝ × ℝ | IsLehmerPair C p.1 p.2}.Infinite := by
  sorry

/-- The Lehmer pair property is monotone in the constant: if $(\gamma, \delta)$ is a Lehmer pair
for $C$, it is one for every smaller $C' \le C$, since `lehmerSum` is nonnegative. -/
@[category test, AMS 11 30]
theorem isLehmerPair_of_le {C C' γ δ : ℝ} (hCC' : C' ≤ C) (h : IsLehmerPair C γ δ) :
    IsLehmerPair C' γ δ := by
  obtain ⟨h1, h2, h3, h4, h5⟩ := h
  refine ⟨h1, h2, h3, h4, le_trans ?_ h5⟩
  have hsum : 0 ≤ lehmerSum γ δ := tsum_nonneg fun _ => by positivity
  exact mul_le_mul_of_nonneg_right hCC' hsum

/-- The Lehmer sum is nonnegative. -/
@[category test, AMS 11 30]
theorem lehmerSum_nonneg (γ δ : ℝ) : 0 ≤ lehmerSum γ δ :=
  tsum_nonneg fun _ => by positivity

/-- If $(\gamma, \delta)$ is a Lehmer pair for some constant $C$, then $0 < \gamma < \delta$ and
both are positive zero ordinates of $\zeta$ on the critical line. -/
@[category test, AMS 11 30]
theorem isLehmerPair_lt_and_zeros {C γ δ : ℝ} (h : IsLehmerPair C γ δ) :
    0 < γ ∧ γ < δ ∧ IsPositiveZeroOrdinate γ ∧ IsPositiveZeroOrdinate δ :=
  ⟨h.1.1, h.2.2.1, h.1, h.2.1⟩

end LehmerPair
