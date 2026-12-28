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
# Smallest number $m$ such that $2^n - m$ and $2^n + m$ are primes


*References:*
- [A113213](https://oeis.org/A113213)
-/

@[expose] public section

namespace OeisA113213

open Nat

/--
a n is the smallest number m such that $2^n - m$ and $2^n + m$ are primes.
Computed by checking elements from $0$ to $2^n$, as any larger $m$ would make
$2^n - m = 0$ which is not prime.
-/
def a (n : ℕ) : ℕ :=
  let s := (List.range (2^n + 1)).filter (fun m => (2^n - m).Prime ∧ (2^n + m).Prime)
  s.headD 0

@[category test, AMS 11]
theorem a_1 : a 1 = 0 := by decide

@[category test, AMS 11]
theorem a_2 : a 2 = 1 := by decide

@[category test, AMS 11]
theorem a_3 : a 3 = 3 := by decide

@[category test, AMS 11]
theorem a_4 : a 4 = 3 := by decide

@[category test, AMS 11]
theorem a_5 : a 5 = 9 := by decide

/-- Whenever a pair exists, the filtered list returns its least offset.
In particular, the value zero can be a genuine minimum, as at $n = 1$. -/
@[category API, AMS 11]
theorem isLeast_a (n : ℕ) (h : ∃ m, (2 ^ n - m).Prime ∧ (2 ^ n + m).Prime) :
    IsLeast {m : ℕ | (2 ^ n - m).Prime ∧ (2 ^ n + m).Prime} (a n) := by
  let s := (List.range (2 ^ n + 1)).filter fun m => (2 ^ n - m).Prime ∧ (2 ^ n + m).Prime
  have hmem (m : ℕ) : m ∈ s ↔ (2 ^ n - m).Prime ∧ (2 ^ n + m).Prime := by
    simp only [s, List.mem_filter, List.mem_range, decide_eq_true_eq]
    exact ⟨And.right, fun hm => ⟨by have := hm.1.pos; omega, hm⟩⟩
  have hs : s.Pairwise (· ≤ ·) := List.pairwise_le_range.filter _
  change IsLeast _ (s.headD 0)
  cases he : s with
  | nil =>
    obtain ⟨m, hm⟩ := h
    have := (hmem m).mpr hm
    simp [he] at this
  | cons m l =>
    rw [he] at hs
    refine ⟨(hmem m).mp (by simp [he]), ?_⟩
    intro k hk
    have hk' := (hmem k).mpr hk
    rw [he, List.mem_cons] at hk'
    rcases hk' with rfl | hk'
    · exact le_rfl
    · exact (List.pairwise_cons.mp hs).1 _ hk'

/-- The existence clause is the Goldbach representation of $2^{n+1}$.
Ordering the two primes recovers a natural-number offset from their midpoint. -/
@[category API, AMS 11]
theorem pair_iff_sum (n : ℕ) :
    (∃ m, (2 ^ n - m).Prime ∧ (2 ^ n + m).Prime) ↔
      ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p + q = 2 ^ (n + 1) := by
  rw [pow_succ (2 : ℕ) n]
  constructor
  · rintro ⟨m, hp, hq⟩
    exact ⟨_, _, hp, hq, by have := hp.pos; omega⟩
  · rintro ⟨p, q, hp, hq, he⟩
    rcases le_total p q with h | h
    · refine ⟨2 ^ n - p, ?_⟩
      rw [show 2 ^ n - (2 ^ n - p) = p by omega, show 2 ^ n + (2 ^ n - p) = q by omega]
      exact ⟨hp, hq⟩
    · refine ⟨2 ^ n - q, ?_⟩
      rw [show 2 ^ n - (2 ^ n - q) = q by omega, show 2 ^ n + (2 ^ n - q) = p by omega]
      exact ⟨hq, hp⟩

/-- A single bounded witness expresses both parts of the conjecture without
relying on the default value of the empty list. -/
@[category test, AMS 11]
theorem conjecture_iff_bounded_pair :
    ((∀ᶠ n : ℕ in Filter.atTop, ∃ m, (2 ^ n - m).Prime ∧ (2 ^ n + m).Prime) ∧
      (fun n : ℕ => (a n : ℝ)) =O[Filter.atTop] (fun n : ℕ => (n ^ 3 : ℝ))) ↔
    ∃ C : ℝ, 0 < C ∧ ∀ᶠ n : ℕ in Filter.atTop, ∃ m : ℕ,
      (2 ^ n - m).Prime ∧ (2 ^ n + m).Prime ∧ (m : ℝ) ≤ C * (n : ℝ) ^ 3 := by
  rw [Asymptotics.isBigO_iff']
  simp only [Real.norm_of_nonneg (Nat.cast_nonneg _), Real.norm_of_nonneg
    (pow_nonneg (Nat.cast_nonneg _) 3)]
  constructor
  · rintro ⟨hex, C, hc, hbound⟩
    refine ⟨C, hc, ?_⟩
    filter_upwards [hex, hbound] with n hn hb
    have h := (isLeast_a n hn).1
    exact ⟨a n, h.1, h.2, hb⟩
  · rintro ⟨C, hc, h⟩
    refine ⟨?_, C, hc, ?_⟩
    · filter_upwards [h] with n hn
      obtain ⟨m, hp, hq, -⟩ := hn
      exact ⟨m, hp, hq⟩
    · filter_upwards [h] with n hn
      obtain ⟨m, hp, hq, hm⟩ := hn
      have hle : a n ≤ m := (isLeast_a n ⟨m, hp, hq⟩).2 ⟨hp, hq⟩
      exact (Nat.cast_le.mpr hle).trans hm

/--
Conjecture: $a(n) = O(n^3)$.

The source defines $a(n)$ as the least $m$ with $2^n - m$ and $2^n + m$ prime, so it
implicitly asserts that such an $m$ exists. Since `a n = 0` when no such $m$ exists, the
existence of a prime pair is stated explicitly for all sufficiently large $n$.
-/
@[category research open, AMS 11]
theorem conjecture :
    (∀ᶠ n : ℕ in Filter.atTop, ∃ m, (2 ^ n - m).Prime ∧ (2 ^ n + m).Prime) ∧
    (fun n : ℕ => (a n : ℝ)) =O[Filter.atTop] (fun n : ℕ => (n ^ 3 : ℝ)) := by
  sorry

end OeisA113213
