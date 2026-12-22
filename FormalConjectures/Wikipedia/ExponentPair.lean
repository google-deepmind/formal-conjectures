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
# Exponent pair conjecture

*References:*
- [Wikipedia](https://en.wikipedia.org/wiki/Van_der_Corput%27s_method)
- [TTY25] T. Tao, T. Trudgian, A. Yang, *New exponent pairs, zero density estimates, and zero
  additive energy estimates: a systematic approach*, [arXiv:2501.16779](https://arxiv.org/abs/2501.16779).
  The definition below is the non-asymptotic form of the definition of an exponent pair in the
  accompanying [Analytic Number Theory Exponent Database](https://github.com/teorth/expdb).
-/

@[expose] public section

open Real Set

namespace ExponentPair

/--
The exponential sum $\sum_{a \le n \le b} e(T F(n/N))$, where $e(x) = e^{2\pi i x}$.
-/
noncomputable def expSum (F : ℝ → ℝ) (T N : ℝ) (a b : ℕ) : ℂ :=
  ∑ n ∈ Finset.Icc a b, Complex.exp (2 * π * Complex.I * (T * F (n / N) : ℝ))

/--
`F` is smooth on $[1, 2]$ and, for every $p \le P$ and $u \in [1, 2]$,
$$\left|F^{(p+1)}(u) - \frac{d^p}{du^p} u^{-\sigma}\right| \le \delta.$$
-/
def IsApproxModelPhase (F : ℝ → ℝ) (σ : ℝ) (P : ℕ) (δ : ℝ) : Prop :=
  ContDiffOn ℝ (⊤ : ℕ∞) F (Icc 1 2) ∧
    ∀ p ≤ P, ∀ u ∈ Icc (1 : ℝ) 2,
      |iteratedDerivWithin (p + 1) F (Icc 1 2) u -
        iteratedDerivWithin p (fun v : ℝ => v ^ (-σ)) (Icc 1 2) u| ≤ δ

/--
The pair $(k, \ell)$ is an exponent pair: it lies in the triangle
$0 \le k \le 1/2 \le \ell \le 1$, $k + \ell \le 1$, and for every $\varepsilon > 0$ and
$\sigma > 0$ there are $\delta > 0$, $P$ and $C$ such that
$$\left|\sum_{n \in I} e(T F(n/N))\right| \le C (T/N)^{k+\varepsilon} N^{\ell+\varepsilon}$$
whenever $T \ge N \ge 1$, $I \subseteq [N, 2N]$ is an interval, and $F$ is within $\delta$ of
the model phase with exponent $\sigma$ through $P$ derivatives.
-/
def IsExponentPair (k l : ℝ) : Prop :=
  (0 ≤ k ∧ k ≤ 1 / 2 ∧ 1 / 2 ≤ l ∧ l ≤ 1 ∧ k + l ≤ 1) ∧
    ∀ ε > 0, ∀ σ > 0, ∃ δ > 0, ∃ P : ℕ, ∃ C : ℝ,
      ∀ (T N : ℝ) (F : ℝ → ℝ) (a b : ℕ), 1 ≤ N → N ≤ T →
        IsApproxModelPhase F σ P δ → N ≤ a → b ≤ 2 * N →
        ‖expSum F T N a b‖ ≤ C * ((T / N) ^ (k + ε) * N ^ (l + ε))

/--
**Exponent pair conjecture**: $(0, 1/2)$ is an exponent pair.
-/
@[category research open, AMS 11]
theorem exponent_pair_conjecture : IsExponentPair 0 (1 / 2) := by
  sorry

/--
The trivial exponent pair $(0, 1)$, from bounding each term of the sum by $1$.
-/
@[category test, AMS 11]
theorem isExponentPair_zero_one : IsExponentPair 0 1 := by
  refine ⟨by norm_num, fun ε hε σ _ => ⟨1, one_pos, 0, 2, ?_⟩⟩
  intro T N F a b hN hNT _ ha hb
  have hcard : ‖expSum F T N a b‖ ≤ ((Finset.Icc a b).card : ℝ) := by
    refine (norm_sum_le _ _).trans ?_
    simp only [Finset.card_eq_sum_ones, Nat.cast_sum, Nat.cast_one]
    refine Finset.sum_le_sum fun n _ => ?_
    rw [Complex.norm_exp]
    simp
  have hc : ((Finset.Icc a b).card : ℝ) ≤ N + 1 := by
    rw [Nat.card_Icc]
    by_cases h : a ≤ b + 1
    · rw [Nat.cast_sub h]; push_cast; linarith
    · have : b + 1 - a = 0 := by omega
      rw [this]; push_cast; linarith
  have h1 : (1 : ℝ) ≤ (T / N) ^ (0 + ε) :=
    Real.one_le_rpow ((one_le_div (by linarith)).2 hNT) (by linarith)
  have h2 : N ≤ N ^ (1 + ε) := by
    calc N = N ^ (1 : ℝ) := (Real.rpow_one N).symm
      _ ≤ N ^ (1 + ε) := Real.rpow_le_rpow_of_exponent_le hN (by linarith)
  have h3 : N * 1 ≤ N ^ (1 + ε) * (T / N) ^ (0 + ε) :=
    mul_le_mul h2 h1 zero_le_one (by positivity)
  nlinarith [hcard, hc, h3]

end ExponentPair
