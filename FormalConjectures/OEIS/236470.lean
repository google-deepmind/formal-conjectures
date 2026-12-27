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
# Twin primes from sums of primes and totients

Let $q_m$ be the $m$-th prime, starting with $q_1 = 2$, and let $\varphi$ be Euler's totient
function. The sequence $a(n)$ counts the integers $0 < k < n$ for which
$p = q_k + \varphi(n-k)$, $p+2$ and $q_p+2$ are all prime.

*References:*
- [A236470](https://oeis.org/A236470)
-/

@[expose] public section

namespace OeisA236470

/-- Number of integers $0 < k < n$ for which $p = q_k + \varphi(n-k)$, $p+2$ and $q_p+2$
are all prime. -/
noncomputable def a (n : ℕ) : ℕ :=
  ∑ k ∈ Finset.Ico 1 n,
    let p := Nat.nth Nat.Prime (k - 1) + (n - k).totient
    if p.Prime ∧ (p + 2).Prime ∧ (Nat.nth Nat.Prime (p - 1) + 2).Prime then 1 else 0

@[category test, AMS 11]
theorem a_1 : a 1 = 0 := by
  simp [a]

@[category test, AMS 11]
theorem a_2 : a 2 = 1 := by
  norm_num [a, -Finset.sum_boole, Finset.sum_Ico_eq_sum_range, Finset.sum_range_succ]

@[category test, AMS 11]
theorem a_3 : a 3 = 1 := by
  norm_num [a, -Finset.sum_boole, Finset.sum_Ico_eq_sum_range, Finset.sum_range_succ]

@[category test, AMS 11]
theorem a_4 : a 4 = 0 := by
  norm_num [a, -Finset.sum_boole, Finset.sum_Ico_eq_sum_range, Finset.sum_range_succ,
    show Nat.totient 3 = 2 by decide]

@[category test, AMS 11]
theorem a_5 : a 5 = 1 := by
  norm_num [a, -Finset.sum_boole, Finset.sum_Ico_eq_sum_range, Finset.sum_range_succ,
    show Nat.totient 3 = 2 by decide,
    show Nat.totient 4 = 2 by decide]

@[category test, AMS 11]
theorem a_14 : a 14 = 2 := by
  norm_num [a, -Finset.sum_boole, Finset.sum_Ico_eq_sum_range, Finset.sum_range_succ,
    show Nat.totient 3 = 2 by decide,
    show Nat.totient 4 = 2 by decide,
    show Nat.totient 5 = 4 by decide,
    show Nat.totient 6 = 2 by decide,
    show Nat.totient 7 = 6 by decide,
    show Nat.totient 8 = 4 by decide,
    show Nat.totient 9 = 6 by decide,
    show Nat.totient 10 = 4 by decide,
    show Nat.totient 11 = 10 by decide,
    show Nat.totient 12 = 4 by decide,
    show Nat.totient 13 = 12 by decide,
    show Nat.nth Nat.Prime 16 = 59 from Nat.nth_count (show Nat.Prime 59 by decide)]

/--
"Conjecture: $a(n) > 0$ for all $n > 948$." — Zhi-Wei Sun, [A236470].
-/
@[category research open, AMS 11]
theorem conjecture (n : ℕ) (hn : 948 < n) : 0 < a n := by
  sorry

end OeisA236470
