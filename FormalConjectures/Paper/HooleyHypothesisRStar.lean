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
# Hooley's Hypothesis $R^*$

In his 1978 paper on the greatest prime factor of values of a cubic polynomial, Christopher Hooley
formulated **Hypothesis $R^*$** on square-root cancellation in incomplete Kloosterman-type
exponential sums of modular inverses.

For integers $q \ge 1$, $a \in \mathbb{Z}$, and $1 \le x \le q$, define the incomplete
modular-inverse sum
$$
  S(a; q, x) = \sum_{\substack{1 \le n \le x \\ \gcd(n, q) = 1}} e\!\left(\frac{a \bar{n}}{q}\right),
$$
where $e(t) = e^{2\pi i t}$ and $\bar{n}$ denotes the multiplicative inverse of $n$ modulo $q$.

**Hooley's Hypothesis $R^*$** asserts that for every $\varepsilon > 0$, there exists a constant
$C = C(\varepsilon) > 0$ such that for all integers $q \ge 1$, $a \in \mathbb{Z}$, and
$1 \le x \le q$,
$$
  |S(a; q, x)| \le C \, x^{1/2} \gcd(a, q)^{1/2} q^{\varepsilon}.
$$
In particular, when $\gcd(a, q) = 1$, this predicts $|S(a; q, x)| \ll_{\varepsilon} x^{1/2} q^{\varepsilon}$.
While the Weil bound together with the Pólya–Vinogradov completion method gives
$|S(a; q, x)| \ll_{\varepsilon} q^{1/2 + \varepsilon} \gcd(a, q)^{1/2}$, achieving square-root
cancellation in the interval length $x$ uniformly over $1 \le x \le q$ remains open.

*References:*
- C. Hooley, *On the greatest prime factor of a cubic polynomial*, J. Reine Angew. Math.
  **303/304** (1978), 21–50.
- É. Fouvry and P. Michel, *Sur certaines sommes d'exponentielles sur les nombres premiers*,
  Ann. Sci. Éc. Norm. Supér. (4) **31** (1998), 93–130.
- J. Bourgain and M. Z. Garaev, *Sumsets of reciprocals in prime fields and multilinear
  Kloosterman sums*, Izv. Math. **78** (2014), 656–707.
-/

@[expose] public section

namespace HooleyHypothesisRStar

/-- The standard analytic number theory additive character $e(t) = e^{2\pi i t}$. -/
noncomputable def e (t : ℝ) : ℂ :=
  Complex.exp (2 * Real.pi * Complex.I * t)

/-- The incomplete modular-inverse (Kloosterman-type) exponential sum
$S(a; q, x) = \sum_{1 \le n \le x,\, \gcd(n, q) = 1} e(a \bar{n} / q)$, where $\bar{n}$ is
the multiplicative inverse of $n$ modulo $q$. -/
noncomputable def incompleteInvSum (a : ℤ) (q x : ℕ) : ℂ :=
  ∑ n ∈ (Finset.Icc 1 x).filter (fun n => Nat.Coprime n q),
    e ((a : ℝ) * (((n : ZMod q)⁻¹.val : ℕ) : ℝ) / (q : ℝ))

/-- **Hooley's Hypothesis $R^*$.**
For every $\varepsilon > 0$, there exists $C > 0$ such that for every integer $q \ge 1$, every
$a \in \mathbb{Z}$, and every $1 \le x \le q$,
$|S(a; q, x)| \le C \, x^{1/2} \gcd(|a|, q)^{1/2} q^{\varepsilon}$. -/
@[category research open, AMS 11]
theorem hooley_hypothesis_r_star :
    ∀ ε : ℝ, 0 < ε →
      ∃ C : ℝ, 0 < C ∧
        ∀ (q : ℕ) (_ : 1 ≤ q) (a : ℤ) (x : ℕ) (_ : 1 ≤ x) (_ : x ≤ q),
          ‖incompleteInvSum a q x‖ ≤
            C * (x : ℝ) ^ (1 / 2 : ℝ) * (Nat.gcd a.natAbs q : ℝ) ^ (1 / 2 : ℝ) *
              (q : ℝ) ^ ε := by
  sorry

/-- **Hooley's Hypothesis $R^*$ (coprime case).**
When $\gcd(|a|, q) = 1$, Hypothesis $R^*$ simplifies to
$|S(a; q, x)| \le C \, x^{1/2} q^{\varepsilon}$ for all $1 \le x \le q$. -/
@[category research open, AMS 11]
theorem hooley_hypothesis_r_star.variants.coprime :
    ∀ ε : ℝ, 0 < ε →
      ∃ C : ℝ, 0 < C ∧
        ∀ (q : ℕ) (_ : 1 ≤ q) (a : ℤ) (_ : Nat.Coprime a.natAbs q) (x : ℕ)
          (_ : 1 ≤ x) (_ : x ≤ q),
          ‖incompleteInvSum a q x‖ ≤ C * (x : ℝ) ^ (1 / 2 : ℝ) * (q : ℝ) ^ ε := by
  sorry

/-- The additive character $e(t) = e^{2\pi i t}$ has unit modulus. -/
@[category test, AMS 11]
theorem norm_e (t : ℝ) : ‖e t‖ = 1 := by
  unfold e
  have h : (2 * Real.pi * Complex.I * (t : ℂ)) = ((2 * Real.pi * t : ℝ) : ℂ) * Complex.I := by
    push_cast
    ring
  rw [h]
  exact Complex.norm_exp_ofReal_mul_I (2 * Real.pi * t)

/-- The additive character $e(t) = e^{2\pi i t}$ is $1$-periodic. -/
@[category test, AMS 11]
theorem e_add_int (t : ℝ) (k : ℤ) : e (t + k) = e t := by
  unfold e
  have h : (2 * Real.pi * Complex.I * ((t + (k : ℝ) : ℝ) : ℂ)) =
      2 * Real.pi * Complex.I * (t : ℂ) + (k : ℂ) * (2 * Real.pi * Complex.I) := by
    push_cast
    ring
  rw [h, Complex.exp_add, Complex.exp_int_mul_two_pi_mul_I, mul_one]

/-- The empty sum at $x = 0$ vanishes. -/
@[category test, AMS 11]
theorem incompleteInvSum_zero_right (a : ℤ) (q : ℕ) : incompleteInvSum a q 0 = 0 := by
  simp [incompleteInvSum]

/-- Trivial triangle-inequality bound: $|S(a; q, x)| \le x$. -/
@[category test, AMS 11]
theorem norm_incompleteInvSum_le (a : ℤ) (q x : ℕ) :
    ‖incompleteInvSum a q x‖ ≤ (x : ℝ) := by
  unfold incompleteInvSum
  calc
    ‖∑ n ∈ (Finset.Icc 1 x).filter (fun n => Nat.Coprime n q),
        e ((a : ℝ) * (((n : ZMod q)⁻¹.val : ℕ) : ℝ) / (q : ℝ))‖
      ≤ ∑ n ∈ (Finset.Icc 1 x).filter (fun n => Nat.Coprime n q),
          ‖e ((a : ℝ) * (((n : ZMod q)⁻¹.val : ℕ) : ℝ) / (q : ℝ))‖ := norm_sum_le _ _
    _ = (((Finset.Icc 1 x).filter (fun n => Nat.Coprime n q)).card : ℝ) := by
          simp [norm_e]
    _ ≤ ((Finset.Icc 1 x).card : ℝ) := by
          exact_mod_cast Finset.card_filter_le _ _
    _ = (x : ℝ) := by
          simp

/-- At $a = 0$ and $x = q \ge 1$, the complete sum $S(0; q, q)$ equals Euler's totient
$\varphi(q)$. -/
@[category test, AMS 11]
theorem incompleteInvSum_zero_left {q : ℕ} (hq : 1 ≤ q) :
    incompleteInvSum 0 q q = (Nat.totient q : ℂ) := by
  unfold incompleteInvSum
  simp only [Int.cast_zero, zero_mul, zero_div, e, Complex.ofReal_zero, mul_zero,
    Complex.exp_zero, Finset.sum_const, nsmul_eq_mul, mul_one]
  norm_cast
  by_cases hq1 : q = 1
  · subst hq1
    decide
  · have hq2 : 2 ≤ q := by omega
    rw [Nat.totient_eq_card_coprime]
    congr 1
    ext n
    simp only [Finset.mem_filter, Finset.mem_Icc, Finset.mem_range]
    constructor
    · rintro ⟨⟨_, hnq⟩, hcop⟩
      refine ⟨lt_of_le_of_ne hnq ?_, hcop.symm⟩
      rintro rfl
      rw [Nat.coprime_self] at hcop
      omega
    · rintro ⟨hnq, hcop⟩
      refine ⟨⟨?_, le_of_lt hnq⟩, hcop.symm⟩
      by_contra h0
      have hn0 : n = 0 := by omega
      subst hn0
      rw [Nat.coprime_zero_right] at hcop
      omega

end HooleyHypothesisRStar
