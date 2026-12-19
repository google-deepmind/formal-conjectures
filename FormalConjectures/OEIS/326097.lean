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
# E.g.f. $A(x)$ with $1 = \sum_{n \ge 0} ((1+x)^n - A(x))^n / n!$

The sequence is $a(k) = k!\,[x^k]\,A(x)$, where the e.g.f. $A(x)$ satisfies
$$1 = \sum_{n \ge 0} \frac{((1+x)^n - A(x))^n}{n!}.$$
The sum converges in the $x$-adic topology. The equation has exactly one solution in
$\mathbb{Q}[[x]]$.

*References:*
- [A326097](https://oeis.org/A326097), Paul D. Hanna, 2019.
-/

@[expose] public section

namespace OeisA326097

open PowerSeries

/-- Hanna's equation $1 = \sum_{n \ge 0} (q(x)^n - A(x))^n / n!$ for a base series $q$.
The infinite sum is taken coefficientwise: for every $m$, the coefficient of $x^m$ in the partial
sums $\sum_{n < N}$ equals that of $1$ for all large $N$. -/
def IsSolution (q A : ℚ⟦X⟧) : Prop :=
  ∀ m : ℕ, ∃ N : ℕ, ∀ N' ≥ N,
    coeff m (∑ n ∈ Finset.range N', (n.factorial : ℚ)⁻¹ • (q ^ n - A) ^ n) = coeff m (1 : ℚ⟦X⟧)

/-- The coefficients $a(k) = k!\,[x^k]\,A(x)$ of an e.g.f. $A(x)$. -/
noncomputable def a (A : ℚ⟦X⟧) (k : ℕ) : ℚ := k.factorial * coeff k A

/-- The constant coefficient of a solution is $1$. -/
@[category API, AMS 5 11]
private lemma coeff_zero_of_isSolution {A : ℚ⟦X⟧} (hA : IsSolution (1 + X) A) :
    coeff 0 A = 1 := by
  obtain ⟨N, hN⟩ := hA 0
  have h := hN (N + 1) (by omega)
  rw [Finset.sum_range_succ, map_add, hN N le_rfl, add_eq_left, coeff_smul, smul_eq_mul,
    mul_eq_zero] at h
  rcases h with h | h
  · exact absurd h (inv_ne_zero (by exact_mod_cast N.factorial_ne_zero))
  · rw [coeff_zero_eq_constantCoeff, map_pow] at h
    have h' := eq_zero_of_pow_eq_zero h
    simp only [map_sub, map_pow, map_add, map_one, constantCoeff_X, add_zero, one_pow,
      sub_eq_zero] at h'
    rw [coeff_zero_eq_constantCoeff_apply, ← h']

/-- Only the terms with $n \le m$ contribute to the coefficient of $x^m$. -/
@[category API, AMS 5 11]
private lemma sum_coeff_of_isSolution {A : ℚ⟦X⟧} (hA : IsSolution (1 + X) A) (m : ℕ) :
    ∑ n ∈ Finset.range (m + 1), (n.factorial : ℚ)⁻¹ * coeff m (((1 + X) ^ n - A) ^ n) =
      coeff m (1 : ℚ⟦X⟧) := by
  have h0 := coeff_zero_of_isSolution hA
  obtain ⟨N, hN⟩ := hA m
  rw [← hN (max N (m + 1)) (le_max_left _ _), map_sum]
  simp only [coeff_smul, smul_eq_mul]
  refine Finset.sum_subset (Finset.range_subset_range.mpr (le_max_right _ _)) fun n hn hnm => ?_
  simp only [Finset.mem_range, not_lt] at hn hnm
  have hX : (X : ℚ⟦X⟧) ∣ (1 + X) ^ n - A := by
    rw [coeff_zero_eq_constantCoeff_apply] at h0
    rw [X_dvd_iff]
    simp [h0]
  rw [X_pow_dvd_iff.mp (pow_dvd_pow_of_dvd hX n) m (by omega), mul_zero]

/-- The coefficient of $x$ in a solution is $1$. -/
@[category API, AMS 5 11]
private lemma coeff_one_of_isSolution {A : ℚ⟦X⟧} (hA : IsSolution (1 + X) A) :
    coeff 1 A = 1 := by
  have h := sum_coeff_of_isSolution hA 1
  simp only [Finset.sum_range_succ, Finset.sum_range_zero, pow_succ, pow_zero, one_mul,
    map_sub, map_add, coeff_one, coeff_X] at h
  norm_num [Nat.factorial] at h
  linarith

/-- The coefficient of $x^2$ in a solution is $1/2$. -/
@[category API, AMS 5 11]
private lemma coeff_two_of_isSolution {A : ℚ⟦X⟧} (hA : IsSolution (1 + X) A) :
    coeff 2 A = 1 / 2 := by
  have h0 := coeff_zero_of_isSolution hA
  have h1 := coeff_one_of_isSolution hA
  have h := sum_coeff_of_isSolution hA 2
  simp only [Finset.sum_range_succ, Finset.sum_range_zero, pow_succ, pow_zero, one_mul,
    coeff_mul, Finset.Nat.sum_antidiagonal_succ, Finset.Nat.antidiagonal_zero,
    Finset.sum_singleton, map_sub, map_add, coeff_one, coeff_X, h0, h1] at h
  norm_num [Nat.factorial] at h
  linarith

/-- The coefficient of $x^3$ in a solution is $11/6$. -/
@[category API, AMS 5 11]
private lemma coeff_three_of_isSolution {A : ℚ⟦X⟧} (hA : IsSolution (1 + X) A) :
    coeff 3 A = 11 / 6 := by
  have h0 := coeff_zero_of_isSolution hA
  have h1 := coeff_one_of_isSolution hA
  have h2 := coeff_two_of_isSolution hA
  have h := sum_coeff_of_isSolution hA 3
  simp only [Finset.sum_range_succ, Finset.sum_range_zero, pow_succ, pow_zero, one_mul,
    coeff_mul, Finset.Nat.sum_antidiagonal_succ, Finset.Nat.antidiagonal_zero,
    Finset.sum_singleton, map_sub, map_add, coeff_one, coeff_X, h0, h1, h2] at h
  norm_num [Nat.factorial] at h
  linarith

/-- The coefficient of $x^4$ in a solution is $20/3$. -/
@[category API, AMS 5 11]
private lemma coeff_four_of_isSolution {A : ℚ⟦X⟧} (hA : IsSolution (1 + X) A) :
    coeff 4 A = 20 / 3 := by
  have h0 := coeff_zero_of_isSolution hA
  have h1 := coeff_one_of_isSolution hA
  have h2 := coeff_two_of_isSolution hA
  have h3 := coeff_three_of_isSolution hA
  have h := sum_coeff_of_isSolution hA 4
  simp only [Finset.sum_range_succ, Finset.sum_range_zero, pow_succ, pow_zero, one_mul,
    coeff_mul, Finset.Nat.sum_antidiagonal_succ, Finset.Nat.antidiagonal_zero,
    Finset.sum_singleton, map_sub, map_add, coeff_one, coeff_X, h0, h1, h2, h3] at h
  norm_num [Nat.factorial] at h
  linarith

@[category test, AMS 5 11]
theorem a_0 (A : ℚ⟦X⟧) (hA : IsSolution (1 + X) A) : a A 0 = 1 := by
  simp [a, coeff_zero_of_isSolution hA]

@[category test, AMS 5 11]
theorem a_1 (A : ℚ⟦X⟧) (hA : IsSolution (1 + X) A) : a A 1 = 1 := by
  simp [a, coeff_one_of_isSolution hA]

@[category test, AMS 5 11]
theorem a_2 (A : ℚ⟦X⟧) (hA : IsSolution (1 + X) A) : a A 2 = 1 := by
  simp [a, coeff_two_of_isSolution hA, Nat.factorial]

@[category test, AMS 5 11]
theorem a_3 (A : ℚ⟦X⟧) (hA : IsSolution (1 + X) A) : a A 3 = 11 := by
  simp [a, coeff_three_of_isSolution hA, Nat.factorial]
  norm_num

@[category test, AMS 5 11]
theorem a_4 (A : ℚ⟦X⟧) (hA : IsSolution (1 + X) A) : a A 4 = 160 := by
  simp [a, coeff_four_of_isSolution hA, Nat.factorial]
  norm_num

/-- Exactly one $A(x) \in \mathbb{Q}[[x]]$ satisfies
$1 = \sum_{n \ge 0} ((1+x)^n - A(x))^n / n!$.

Proved by Wentao Li, with AI assistance. -/
@[category API, AMS 5 11 13, formal_proof using lean4 at
  "https://palomar-registry.org/entry.html?id=PALOMAR-2026-11-16-000002"]
theorem existsUnique_isSolution : ∃! A : ℚ⟦X⟧, IsSolution (1 + X) A := by
  sorry

/--
"a(4*n+2) = 1 (mod 2), otherwise the terms a(k) are even for k > 3 (conjecture)."
- Paul D. Hanna, Jun 06 2019.

This theorem is a slightly stronger form. It also shows that every $a(k)$ is an integer, and it
gives the parity of $a(0)$, $a(1)$ and $a(3)$: $a(k)$ is odd if and only if $k \in \{0, 1, 3\}$
or $k \equiv 2 \pmod 4$.

Proved by Wentao Li, with AI assistance.
-/
@[category research solved, AMS 5 11 13, formal_proof using lean4 at
  "https://palomar-registry.org/entry.html?id=PALOMAR-2026-11-16-000002"]
theorem conjecture (A : ℚ⟦X⟧) (hA : IsSolution (1 + X) A) (k : ℕ) :
    ∃ z : ℤ, a A k = z ∧ (Odd z ↔ k = 0 ∨ k = 1 ∨ k = 3 ∨ k % 4 = 2) := by
  sorry

end OeisA326097

end
