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

A *Lehmer pair* is a pair of zeros of the Riemann zeta function $\\zeta$ that are unusually close
together. The notion is named after Derrick Henry Lehmer, who discovered the close pair of zeros
$\\tfrac12 + i\\,7005.06266\\dots$ and $\\tfrac12 + i\\,7005.10056\\dots$.

Following Tao, assume the Riemann hypothesis and that all zeros are simple, so that the zeros in
the critical strip are $\\tfrac12 + i\\gamma$ with real ordinates $\\gamma$. Enumerating the positive
ordinates in increasing order as $\\gamma_1 < \\gamma_2 < \\dots$, a pair of adjacent ordinates
$\\gamma_n < \\gamma_{n+1}$ is a Lehmer pair (for a fixed constant $C > 5/4$) if
$$\\frac{1}{(\\gamma_n - \\gamma_{n+1})^2} \\ge C \\sum_{m \\notin \\{n, n+1\\}}
  \\left(\\frac{1}{(\\gamma_m - \\gamma_n)^2} + \\frac{1}{(\\gamma_m - \\gamma_{n+1})^2}\\right).$$
The specific value of $C$ is not important; any constant larger than $5/4$ works for the known
applications. It is an open question whether there are infinitely many Lehmer pairs.

Here the ordinates are taken to be the imaginary parts of *all* zeros of $\\zeta$, including the
negative ones (the conjugates) and the trivial zeros $-2, -4, \\dots$, whose imaginary part is
$0$.

*References:*
- [Wikipedia, Lehmer pair](https://en.wikipedia.org/wiki/Lehmer_pair)
- T. Tao, [Lehmer pairs and GUE](https://terrytao.wordpress.com/2018/01/20/lehmer-pairs-and-gue/),
  What's new, 20 January 2018.
- G. Csordas, W. Smith and R. S. Varga, *Lehmer pairs of zeros, the de Bruijn-Newman constant
  $\\Lambda$, and the Riemann hypothesis*, Constr. Approx. 10 (1994), 107–129.
-/

@[expose] public section

namespace LehmerPair

/-- The sum $\\sum_{m \\notin \\{n, n+1\\}} \\left(\\frac{1}{(\\gamma_m - \\gamma)^2} +
\\frac{1}{(\\gamma_m - \\delta)^2}\\right)$ over all zeros of $\\zeta$ whose imaginary part is
neither $\\gamma$ nor $\\delta$. -/
noncomputable def lehmerSum (γ δ : ℝ) : ℝ :=
  ∑' ρ : {ρ : ℂ // riemannZeta ρ = 0 ∧ ρ.im ≠ γ ∧ ρ.im ≠ δ},
    (1 / ((ρ : ℂ).im - γ) ^ 2 + 1 / ((ρ : ℂ).im - δ) ^ 2)

/--
$\\gamma < \\delta$ form a *Lehmer pair* (with constant $C$) if both are imaginary parts of zeros
of $\\zeta$, no zero of $\\zeta$ has imaginary part strictly between them (they are adjacent), and
$$\\frac{1}{(\\gamma - \\delta)^2} \\ge C \\sum_{m \\notin \\{n, n+1\\}}
  \\left(\\frac{1}{(\\gamma_m - \\gamma)^2} +
  \\frac{1}{(\\gamma_m - \\delta)^2}\\right).$$
-/
def IsLehmerPair (C γ δ : ℝ) : Prop :=
  γ < δ ∧
  (∃ ρ : ℂ, riemannZeta ρ = 0 ∧ ρ.im = γ) ∧
  (∃ ρ : ℂ, riemannZeta ρ = 0 ∧ ρ.im = δ) ∧
  (∀ ρ : ℂ, riemannZeta ρ = 0 → ¬ (γ < ρ.im ∧ ρ.im < δ)) ∧
  C * lehmerSum γ δ ≤ 1 / (γ - δ) ^ 2

/--
**Are there infinitely many Lehmer pairs?** For a fixed constant $C > 5/4$, are there infinitely
many pairs of adjacent ordinates of zeros of $\\zeta$ forming a Lehmer pair with constant $C$?
-/
@[category research open, question, AMS 11 30]
theorem infinite_lehmer_pairs (C : ℝ) (hC : 5 / 4 < C) :
    {p : ℝ × ℝ | IsLehmerPair C p.1 p.2}.Infinite := by
  sorry

/-- The Lehmer pair property is monotone in the constant: if $(\\gamma, \\delta)$ is a Lehmer pair
for $C$, it is one for every smaller $C' \\le C$, since `lehmerSum` is nonnegative. -/
@[category test, AMS 11 30]
theorem isLehmerPair_of_le {C C' γ δ : ℝ} (hCC' : C' ≤ C) (h : IsLehmerPair C γ δ) :
    IsLehmerPair C' γ δ := by
  obtain ⟨h1, h2, h3, h4, h5⟩ := h
  refine ⟨h1, h2, h3, h4, le_trans ?_ h5⟩
  have hsum : 0 ≤ lehmerSum γ δ := tsum_nonneg fun ρ => by positivity
  exact mul_le_mul_of_nonneg_right hCC' hsum

/-- The Lehmer sum is nonnegative. -/
@[category test, AMS 11 30]
theorem lehmerSum_nonneg (γ δ : ℝ) : 0 ≤ lehmerSum γ δ :=
  tsum_nonneg fun ρ => by positivity

/-- If $(\gamma, \delta)$ is a Lehmer pair for some constant $C$, then $\gamma < \delta$ and both
are imaginary parts of zeros of $\zeta$. -/
@[category test, AMS 11 30]
theorem isLehmerPair_lt_and_zeros {C γ δ : ℝ} (h : IsLehmerPair C γ δ) :
    γ < δ ∧ (∃ ρ : ℂ, riemannZeta ρ = 0 ∧ ρ.im = γ) ∧
      (∃ ρ : ℂ, riemannZeta ρ = 0 ∧ ρ.im = δ) :=
  ⟨h.1, h.2.1, h.2.2.1⟩

end LehmerPair
