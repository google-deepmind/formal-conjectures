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
# Lesser twin primes between consecutive powers of two

For $n \ge 1$, count the primes $p$ in $(2^n,2^{n+1}]$ for which $p+2$ is prime.
The larger prime can lie outside the interval, as in the pair $(3,5)$ for $n=1$.

*References:*
- [A095017](https://oeis.org/A095017)
- [A001359](https://oeis.org/A001359)
-/

@[expose] public section

namespace OeisA95017

/-- Count lesser twin primes in $(2^n,2^{n+1}]$. This formula gives $a(0)=0$. -/
def a (n : ℕ) : ℕ :=
  ((Finset.Ioc (2 ^ n) (2 ^ (n + 1))).filter fun p : ℕ => p.Prime ∧ (p + 2).Prime).card

/-- The pair $(3,5)$ contributes because $2<3\le 4$. -/
@[category test, AMS 11]
theorem a_1 : a 1 = 1 := by decide +kernel

@[category test, AMS 11]
theorem a_2 : a 2 = 1 := by decide +kernel

@[category test, AMS 11]
theorem a_3 : a 3 = 1 := by decide +kernel

@[category test, AMS 11]
theorem a_4 : a 4 = 2 := by decide +kernel

@[category test, AMS 11]
theorem a_5 : a 5 = 2 := by decide +kernel

@[category test, AMS 11]
theorem a_6 : a 6 = 3 := by decide +kernel

/-- The interval $(1,2]$ lies before the official offset and contains no lesser twin prime. -/
@[category test, AMS 11]
theorem a_0 : a 0 = 0 := by decide +kernel

/-- The two lesser twin primes in $(16,32]$ are $17$ and $29$. -/
@[category test, AMS 11]
theorem lesser_twins_at_four :
    ((Finset.Ioc 16 32).filter fun p : ℕ => p.Prime ∧ (p + 2).Prime) = {17, 29} := by
  decide +kernel

/-- Only the smaller member of the pair is constrained by the endpoints. -/
@[category API, AMS 11]
theorem a_pos_iff (n : ℕ) :
    0 < a n ↔ ∃ p : ℕ, 2 ^ n < p ∧ p ≤ 2 ^ (n + 1) ∧ p.Prime ∧ (p + 2).Prime := by
  rw [a, Finset.card_pos]
  simp only [Finset.Nonempty, Finset.mem_filter, Finset.mem_Ioc, and_assoc]

/--
"Conjecture: a(n) > 0 for all n."

The sequence starts at $n=1$.
-/
@[category research open, AMS 11]
theorem lesser_twin_in_each_interval : ∀ n : ℕ, 1 ≤ n → 0 < a n := by
  sorry

end OeisA95017
