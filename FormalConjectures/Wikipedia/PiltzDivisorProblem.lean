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
# Piltz divisor problem

*References:*
- [Wikipedia: Divisor summatory function](https://en.wikipedia.org/wiki/Divisor_summatory_function#Piltz_divisor_problem)
- [Wikipedia: List of unsolved problems in mathematics](https://en.wikipedia.org/wiki/List_of_unsolved_problems_in_mathematics)

Let $d_k(n)$ be the number of ways to write $n$ as an ordered product of $k$ positive integers, and
let $D_k(x) = \sum_{n \le x} d_k(n)$. Then $D_k(x) = x P_k(\log x) + \Delta_k(x)$, where
$x P_k(\log x)$ is the residue at $s = 1$ of $\zeta(s)^k x^s / s$ (a polynomial of degree $k - 1$
in $\log x$, multiplied by $x$). The **Piltz divisor problem** asks for the smallest exponent
$\alpha_k$ such that $\Delta_k(x) = O(x^{\alpha_k + \varepsilon})$ for every $\varepsilon > 0$.
Titchmarsh conjectured that $\alpha_k = \frac{k-1}{2k}$ for every $k \ge 2$. The case $k = 2$ is
the Dirichlet divisor problem (`DirichletDivisorProblem.dirichlet_divisor_problem`).
-/

@[expose] public section

open Complex Filter Asymptotics

namespace PiltzDivisorProblem

/--
The Piltz divisor function $d_k(n)$: the number of ordered $k$-tuples of positive integers whose
product is $n$. It is defined recursively by $d_0(n) = [n = 1]$ and
$d_{k+1}(n) = \sum_{d \mid n} d_k(d)$, so $d_1(n) = 1$ and $d_2(n)$ is the number of divisors
of $n$.
-/
def piltzDivisor : ℕ → ℕ → ℕ
  | 0, n => if n = 1 then 1 else 0
  | k + 1, n => ∑ d ∈ n.divisors, piltzDivisor k d

/-- The summatory function $D_k(x) = \sum_{n \le x} d_k(n)$. -/
noncomputable def piltzSummatory (k : ℕ) (x : ℝ) : ℝ :=
  ∑ n ∈ Finset.Icc 1 ⌊x⌋₊, (piltzDivisor k n : ℝ)

/--
The main term $x P_k(\log x)$ of $D_k(x)$, defined as the residue at $s = 1$ of
$\zeta(s)^k x^s / s$, computed as $(2\pi i)^{-1} \oint_{|s - 1| = 1/2} \zeta(s)^k x^s / s \, ds$.
The circle of radius $1/2$ encloses the pole $s = 1$ but not $s = 0$.
-/
noncomputable def piltzMainTerm (k : ℕ) (x : ℝ) : ℂ :=
  (2 * Real.pi * I)⁻¹ *
    ∮ s in C(1, 1 / 2), riemannZeta s ^ k * (x : ℂ) ^ s / s

/-- The error term $\Delta_k(x) = D_k(x) - x P_k(\log x)$. -/
noncomputable def piltzError (k : ℕ) (x : ℝ) : ℝ :=
  piltzSummatory k x - (piltzMainTerm k x).re

/--
**Piltz divisor problem (Titchmarsh's conjecture).** For every $k \ge 2$ and every
$\varepsilon > 0$, $\Delta_k(x) = O\left(x^{\frac{k-1}{2k} + \varepsilon}\right)$.
-/
@[category research open, AMS 11]
theorem piltz_divisor_problem (k : ℕ) (hk : 2 ≤ k) :
    ∀ ε > (0 : ℝ),
      piltzError k =O[atTop] fun x => x ^ (((k : ℝ) - 1) / (2 * k) + ε) := by
  sorry

/-- $d_2(n)$ is the number of divisors of $n$. -/
@[category test, AMS 11]
theorem piltzDivisor_two (n : ℕ) : piltzDivisor 2 n = n.divisors.card := by
  simp only [piltzDivisor]
  rw [Finset.card_eq_sum_ones]
  refine Finset.sum_congr rfl fun d hd => ?_
  rw [Finset.sum_eq_single 1]
  · simp
  · intro b _ hb
    simp [hb]
  · intro h
    exact absurd (Nat.one_mem_divisors.mpr (Nat.pos_of_mem_divisors hd).ne') h

/-- $d_3(6) = 9$: the ordered triples of positive integers with product $6$ are the permutations of
$(1, 1, 6)$ (3 of them) and of $(1, 2, 3)$ (6 of them). -/
@[category test, AMS 11]
theorem piltzDivisor_three_six : piltzDivisor 3 6 = 9 := by
  decide

/-- $d_3(8) = 10$. -/
@[category test, AMS 11]
theorem piltzDivisor_three_eight : piltzDivisor 3 8 = 10 := by
  decide

/-- $D_2(10) = 27$. -/
@[category test, AMS 11]
theorem piltzSummatory_two_ten : piltzSummatory 2 10 = 27 := by
  simp only [piltzSummatory, Nat.floor_ofNat]
  norm_cast

/-- $D_3(10) = 53$. -/
@[category test, AMS 11]
theorem piltzSummatory_three_ten : piltzSummatory 3 10 = 53 := by
  simp only [piltzSummatory, Nat.floor_ofNat]
  norm_cast

/--
The main term is a residue at $s = 1$: for $k = 0$ the integrand $\zeta(s)^0 x^s / s = x^s / s$ is
holomorphic inside $|s - 1| = 1/2$, so the main term vanishes. For $k \ge 1$ the pole of
$\zeta(s)^k$ at $s = 1$ makes it nonzero.
-/
@[category test, AMS 11]
theorem piltzMainTerm_zero {x : ℝ} (hx : 0 < x) : piltzMainTerm 0 x = 0 := by
  have hxc : (x : ℂ) ≠ 0 := by exact_mod_cast hx.ne'
  have hd : DifferentiableOn ℂ (fun s : ℂ => riemannZeta s ^ 0 * (x : ℂ) ^ s / s)
      (Metric.closedBall 1 |(1 / 2 : ℝ)|) := by
    intro s hs
    have hs0 : s ≠ 0 := by
      intro h
      rw [h, Metric.mem_closedBall, dist_zero_left] at hs
      norm_num at hs
    have h1 : DifferentiableAt ℂ (fun s : ℂ => (x : ℂ) ^ s) s :=
      (differentiable_id.const_cpow (Or.inl hxc)).differentiableAt
    simp only [pow_zero, one_mul]
    exact (h1.div differentiableAt_id hs0).differentiableWithinAt
  simp only [piltzMainTerm]
  rw [DiffContOnCl.circleIntegral_eq_zero (by norm_num) ((hd.mono (by rw [closure_ball _ (by norm_num), abs_of_pos (by norm_num)])).diffContOnCl), mul_zero]

/--
The main term is a residue at $s = 1$: for $k = 1$, $D_1(x) = \lfloor x \rfloor$ and
$\zeta(s) x^s / s$ has residue $x$ at $s = 1$, so the main term is $x$.
-/
@[category test, AMS 11]
theorem piltzMainTerm_one {x : ℝ} (hx : 0 < x) : piltzMainTerm 1 x = x := by
  have hxc : (x : ℂ) ≠ 0 := by exact_mod_cast hx.ne'
  let g : ℂ → ℂ := fun s => riemannZeta₁ s * (x : ℂ) ^ s / s
  have hg : DiffContOnCl ℂ g (Metric.ball 1 (1 / 2)) := by
    apply DifferentiableOn.diffContOnCl
    rw [closure_ball _ (by norm_num)]
    intro s hs
    have hs0 : s ≠ 0 := by
      intro h
      rw [h, Metric.mem_closedBall, dist_zero_left] at hs
      norm_num at hs
    have h1 : DifferentiableAt ℂ (fun s : ℂ => (x : ℂ) ^ s) s :=
      (differentiable_id.const_cpow (Or.inl hxc)).differentiableAt
    exact ((differentiable_riemannZeta₁.differentiableAt.mul h1).div differentiableAt_id
      hs0).differentiableWithinAt
  have hcongr : (∮ s in C(1, 1 / 2), riemannZeta s ^ 1 * (x : ℂ) ^ s / s) =
      ∮ s in C(1, 1 / 2), (s - 1)⁻¹ • g s := by
    refine circleIntegral.integral_congr (by norm_num) fun s hs => ?_
    have hs1 : s ≠ 1 := by
      intro h
      rw [h, Metric.mem_sphere, dist_self] at hs
      norm_num at hs
    simp only [g, pow_one, smul_eq_mul, riemannZeta_eq_inv_sub_mul hs1]
    ring
  simp only [piltzMainTerm]
  rw [hcongr, hg.circleIntegral_sub_inv_smul (Metric.mem_ball_self (by norm_num)), smul_eq_mul,
    ← mul_assoc, inv_mul_cancel₀ (by simp [Real.pi_ne_zero, I_ne_zero]), one_mul]
  simp [g]

end PiltzDivisorProblem
