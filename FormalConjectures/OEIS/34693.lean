/-
Copyright 2025 The Formal Conjectures Authors.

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
# Smallest number $k$ such that $kn + 1$ is prime

*References:*
- [A34693](https://oeis.org/A34693)
-/

@[expose] public section

namespace OeisA34693

open Filter

/-- Smallest number $k$ such that $kn + 1$ is prime. -/
noncomputable def a (n : ℕ) : ℕ := Nat.nth (fun k ↦ (k * n + 1).Prime) 0

@[category test, AMS 11]
theorem a_0 : a 0 = 0 := by simp [a]

@[category test, AMS 11]
theorem a_1 : a 1 = 1 := by
  conv_rhs => rw [← Nat.nth_count (p := fun k ↦ (k + 1).Prime) (n := 1) (by norm_num)]
  aesop (add simp [a])

@[category test, AMS 11]
theorem a_2 : a 2 = 1 := by
  conv_rhs => rw [← Nat.nth_count (p := fun k ↦ (k * 2 + 1).Prime) (n := 1) (by norm_num)]
  aesop (add simp [a])

@[category test, AMS 11]
theorem a_3 : a 3 = 2 := by
  conv_rhs => rw [← Nat.nth_count (p := fun k ↦ (k * 3 + 1).Prime) (n := 2) (by norm_num)]
  aesop (add simp [a])

@[category test, AMS 11]
theorem a_7 : a 7 = 4 := by
  conv_rhs => rw [← Nat.nth_count (p := fun k ↦ (k * 7 + 1).Prime) (n := 4) (by norm_num)]
  aesop (add simp [a])

/-- Conjecture: for every $n > 1$ there exists a number $k < n$ such that $nk + 1$ is a prime. -/
@[category research open, AMS 11]
theorem exists_k {n : ℕ} (hn : 1 < n) : ∃ k < n, (n * k + 1).Prime := by
  sorry

/-- A stronger conjecture: for every n there exists a number $k < 1 + n^{0.75}$ such that
$nk + 1$ is a prime. -/
@[category research open, AMS 11]
theorem exists_k_stronger {n : ℕ} (hn : 0 < n) : ∃ k : ℕ,
    k < 1 + (Real.nthRoot 4 n) ^ 3 ∧ (n * k + 1).Prime := by
  sorry

/-- The expression $1 + n^{0.74}$ does not work as an upper bound. -/
@[category research solved, AMS 11]
theorem exists_k_best_possible : ∃ n > (0 : ℕ), ∀ (k : ℕ),
    k < 1 + (Real.nthRoot 100 n) ^ 74 → ¬(n * k + 1).Prime := by
  refine ⟨19, by norm_num, ?_⟩
  have hy : Real.nthRoot 100 ((19 : ℕ) : ℝ) = (19 : ℝ) ^ (((100 : ℕ) : ℝ))⁻¹ := by
    simp only [Real.nthRoot]
    rw [ite_eq_left (by decide : Even 100)]
    norm_num
  have h100 : (Real.nthRoot 100 ((19 : ℕ) : ℝ)) ^ (100 : ℕ) = 19 := by
    rw [hy]; exact Real.rpow_inv_natCast_pow (by norm_num) (by norm_num)
  have hb : (Real.nthRoot 100 ((19 : ℕ) : ℝ)) ^ 74 ≤ 9 := by
    apply le_of_pow_le_pow_left₀ (n := 100) (by norm_num) (by norm_num)
    have e : ((Real.nthRoot 100 ((19 : ℕ) : ℝ)) ^ (74 : ℕ)) ^ (100 : ℕ)
        = ((Real.nthRoot 100 ((19 : ℕ) : ℝ)) ^ (100 : ℕ)) ^ (74 : ℕ) := by
      rw [← pow_mul, ← pow_mul, Nat.mul_comm]
    rw [e, h100]
    norm_num
  intro k hk
  have hk10 : (k : ℝ) < 10 := by linarith
  have hk10' : k < 10 := by exact_mod_cast hk10
  interval_cases k <;> norm_num

/-- Ordowski's conjecture: $a(n) = O(\log(n)\log(\log(n)))$.
An external Lean formalization gives a [refutation](https://github.com/AItoBit/formal-conjectures/blob/8fdab98dc4d029b5aff9037d9cd1978e91b245f5/OEISCompanion/Batch04/Greathouse.lean#L333-L340),
using OpenAI's long-prime-gap covering results. -/
@[category research open, AMS 11]
theorem a_isBigO : (fun n ↦ (a n : ℝ)) =O[atTop] (fun n ↦ Real.log n * Real.log (Real.log n)) := by
  sorry

/-- Greathouse's counter-conjecture to `a_isBigO`: $a(n) / (\log n \log \log n)$ is unbounded.
The same external [Lean formalization](https://github.com/AItoBit/formal-conjectures/blob/8fdab98dc4d029b5aff9037d9cd1978e91b245f5/OEISCompanion/Batch04/Greathouse.lean#L333-L340) proves this statement. -/
@[category research open, AMS 11]
theorem a_unbounded : ¬BddAbove (Set.range fun n ↦ a n / (Real.log n * Real.log (Real.log n))) := by
  sorry

end OeisA34693
