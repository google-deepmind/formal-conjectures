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
# Writing $n = p + q$ with $p$ and $2pq + 1$ prime

$a(n)$ is the number of ways to write $n = p + q$ with $p$ and $2pq + 1$ both prime.
Here $q$ need not be prime.

*References:*
- [A219864](https://oeis.org/A219864)
- Zhi-Wei Sun, *Conjectures involving primes and quadratic forms*,
  [arXiv:1211.1588](https://arxiv.org/abs/1211.1588)
-/

@[expose] public section

namespace OeisA219864

open Filter

/-- The number of ways to write $n = p + q$ with $p$ and $2pq + 1$ both prime.
Here $p$ ranges over the primes $p \le n$, and $q = n - p$. -/
def a (n : ℕ) : ℕ :=
  ((Finset.range (n + 1)).filter fun p => p.Prime ∧ (2 * p * (n - p) + 1).Prime).card

@[category test, AMS 11]
theorem a_3 : a 3 = 1 := by decide

@[category test, AMS 11]
theorem a_6 : a 6 = 3 := by decide

@[category test, AMS 11]
theorem a_7 : a 7 = 0 := by decide

@[category test, AMS 11]
theorem a_10 : a 10 = 2 := by decide

@[category test, AMS 11]
theorem a_13 : a 13 = 1 := by decide

/--
$a(n) > 0$ for all $n > 7$, i.e. every integer $n > 7$ can be written as $p + q$ with
$p$ and $2pq + 1$ both prime.
This has been verified for $n$ up to $3 \cdot 10^8$.
- Zhi-Wei Sun, Nov 30 2012
-/
@[category research open, AMS 11]
theorem conjecture (n : ℕ) (hn : 7 < n) : 0 < a n := by
  sorry

/--
Every integer $n > 7$ can be written as $p + q$ with $p$ and $2pq + 1$ both prime.
This is `conjecture` stated without the counting function `a`.
-/
@[category research open, AMS 11]
theorem conjecture.variants.exists (n : ℕ) (hn : 7 < n) :
    ∃ p q : ℕ, p.Prime ∧ p + q = n ∧ (2 * p * q + 1).Prime := by
  sorry

/--
For each odd integer $m$ with $m \not\equiv 5 \pmod 6$, every sufficiently large integer $n$ can be
written as $p + q$ with $q > 0$ such that $p$ and $2pq + m$ are both prime.
- Zhi-Wei Sun
-/
@[category research open, AMS 11]
theorem conjecture.variants.general (m : ℤ) (hm : Odd m) (hm6 : m % 6 ≠ 5) :
    ∀ᶠ n in atTop, ∃ p q : ℕ, p.Prime ∧ 0 < q ∧ p + q = n ∧ Prime (2 * p * q + m : ℤ) := by
  sorry

/--
Every integer $n > 4190$ can be written as $p + q$ with $p$, $2pq + 1$ and $2pq + 7$ all prime.
- Zhi-Wei Sun
-/
@[category research open, AMS 11]
theorem conjecture.variants.one_and_seven (n : ℕ) (hn : 4190 < n) :
    ∃ p q : ℕ, p.Prime ∧ p + q = n ∧ (2 * p * q + 1).Prime ∧ (2 * p * q + 7).Prime := by
  sorry

/--
Every even integer $n > 1558$ can be written as $p + q$ with $p$, $q$ and $2pq + 3$ all prime.
- Zhi-Wei Sun
-/
@[category research open, AMS 11]
theorem conjecture.variants.even (n : ℕ) (hn : 1558 < n) (he : Even n) :
    ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p + q = n ∧ (2 * p * q + 3).Prime := by
  sorry

end OeisA219864
