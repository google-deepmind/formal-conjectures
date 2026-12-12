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
# Ore's harmonic numbers

A001599 lists the positive integers whose positive divisors have an integral harmonic mean.
Equivalently, $n$ belongs to the sequence when
$\sigma_1(n) \mid n\sigma_0(n)$, where $\sigma_1(n)$ is the sum of the divisors of $n$ and
$\sigma_0(n)$ is their number.

*References:*
- [A001599](https://oeis.org/A001599)
-/

@[expose] public section

namespace OeisA1599

open scoped ArithmeticFunction.sigma

/-- A positive integer $n$ belongs to A001599 when
$\sigma_1(n) \mid n\sigma_0(n)$. -/
def A (n : ℕ) : Prop :=
  0 < n ∧ σ 1 n ∣ n * σ 0 n

@[category test, AMS 11]
theorem not_a_0 : ¬ A 0 := by
  simp [A]

@[category test, AMS 11]
theorem not_a_2 : ¬ A 2 := by
  unfold A
  decide

@[category test, AMS 11]
theorem not_a_3 : ¬ A 3 := by
  unfold A
  decide

@[category test, AMS 11]
theorem a_1 : A 1 := by
  refine ⟨by norm_num, ?_⟩
  decide

@[category test, AMS 11]
theorem a_6 : A 6 := by
  refine ⟨by norm_num, ?_⟩
  decide

@[category test, AMS 11]
theorem a_28 : A 28 := by
  refine ⟨by norm_num, ?_⟩
  decide

@[category test, AMS 11]
theorem a_140 : A 140 := by
  refine ⟨by norm_num, ?_⟩
  decide

@[category test, AMS 11]
theorem a_270 : A 270 := by
  refine ⟨by norm_num, ?_⟩
  decide

/-- For a harmonic number $n>1$, the divisor sum and $n$ have a common prime factor. -/
@[category API, AMS 11]
theorem not_coprime_sigma_one {n : ℕ} (hn : A n) (h : 1 < n) :
    ¬ n.Coprime (σ 1 n) := by
  intro hc
  have hd := hc.symm.dvd_of_dvd_mul_left hn.2
  have hlt : σ 0 n < σ 1 n := by
    rw [ArithmeticFunction.sigma_zero_apply, ArithmeticFunction.sigma_one_apply]
    simpa using (Finset.sum_lt_sum (s := n.divisors) (f := fun _ ↦ (1 : ℕ))
      (g := fun d ↦ d) (fun _ hd ↦ Nat.pos_of_mem_divisors hd)
      ⟨n, Nat.mem_divisors_self n hn.1.ne', h⟩)
  exact Nat.not_dvd_of_pos_of_lt (ArithmeticFunction.sigma_pos_iff.mpr hn.1) hlt hd

/-- No prime power is harmonic. -/
@[category API, AMS 11]
theorem not_a_of_isPrimePow {n : ℕ} (hn : IsPrimePow n) : ¬ A n := by
  intro h
  apply not_coprime_sigma_one h hn.one_lt
  obtain ⟨p, k, hp, _, rfl⟩ := (isPrimePow_nat_iff n).mp hn
  apply Nat.Coprime.pow_left
  rw [ArithmeticFunction.sigma_one_apply_prime_pow hp, Finset.sum_range_succ', pow_zero,
    hp.coprime_iff_not_dvd]
  have hd : p ∣ ∑ i ∈ Finset.range k, p ^ (i + 1) :=
    Finset.dvd_sum fun i _ ↦ dvd_pow_self p (Nat.succ_ne_zero i)
  rw [Nat.dvd_add_right hd]
  exact hp.not_dvd_one

/--
"Ore conjectured that 1 is the only odd harmonic number."

*Reference:* [A001599](https://oeis.org/A001599)
-/
@[category research open, AMS 11]
theorem eq_one_of_odd_of_a {n : ℕ} (hn : A n) (hodd : Odd n) : n = 1 := by
  sorry

end OeisA1599
