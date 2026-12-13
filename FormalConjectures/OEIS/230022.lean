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
# Distinct prime counts in intervals of equal length

For $0 \le k < n$, count the primes in $(kn,(k+1)n]$. The term $a(n)$ is the number of
distinct counts. For instance, the counts $2,1,1$ for $n = 3$ give $a(3) = 2$.

*References:*
- [A230022](https://oeis.org/A230022)
- [A000720](https://oeis.org/A000720)
- Z.-W. Sun, [Problems on combinatorial properties of primes](https://arxiv.org/abs/1402.6641),
  Conjecture 2.10 for part (i).
-/

@[expose] public section

namespace OeisA230022

/-- The set of values of $\pi((k+1)n)-\pi(kn)$ for $0 \le k < n$. -/
def primeCounts (n : ℕ) : Finset ℕ :=
  (Finset.range n).image fun k =>
    Nat.primeCounting ((k + 1) * n) - Nat.primeCounting (k * n)

/-- The number of distinct counts, including zero if any interval contains no prime. -/
def a (n : ℕ) : ℕ := (primeCounts n).card

@[category test, AMS 11]
theorem a_1 : a 1 = 1 := by decide

@[category test, AMS 11]
theorem a_2 : a 2 = 1 := by decide

@[category test, AMS 11]
theorem a_3 : a 3 = 2 := by decide

@[category test, AMS 11]
theorem a_4 : a 4 = 2 := by decide

@[category test, AMS 11]
theorem a_5 : a 5 = 3 := by decide

@[category test, AMS 11]
theorem a_0 : a 0 = 0 := by decide

@[category test, AMS 11]
theorem prime_counts_one : primeCounts 1 = {0} := by decide

@[category test, AMS 11]
theorem prime_counts_three : primeCounts 3 = {1, 2} := by decide

/-- Each of the $n$ intervals contributes at most one new count. -/
@[category API, AMS 11]
theorem a_le (n : ℕ) : a n ≤ n := by
  unfold a primeCounts
  exact Finset.card_image_le.trans (Finset.card_range n).le

/--
"Conjecture: (i) a(n) is at least sqrt(n-1) for each n > 0, and equality holds only when
n is 2 or 26."

We square both sides of $a(n) \ge \sqrt{n-1}$, which are nonnegative.
-/
@[category research open, AMS 11]
theorem conjecture_1 (n : ℕ) (hn : 0 < n) :
    n - 1 ≤ a n ^ 2 ∧ (a n ^ 2 = n - 1 → n = 2 ∨ n = 26) := by
  sorry

/--
"(ii) The sequence contains all positive integers."
-/
@[category research open, AMS 11]
theorem conjecture_2 (m : ℕ) (hm : 0 < m) : ∃ n : ℕ, 0 < n ∧ a n = m := by
  sorry

end OeisA230022
