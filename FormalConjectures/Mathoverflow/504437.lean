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
# Mathoverflow 504437

Zhi-Wei Sun conjectures that for every integer $n>5$, the even number $2n$ can be written as
$$2n=p+p'+2^a+2^b,$$
where $p$ is prime, $p'$ is the first prime after $p$, and $a,b$ are positive integers.
The exponents $a$ and $b$ need not be distinct.

*References:*
- [mathoverflow/504437](https://mathoverflow.net/questions/504437), asked by user
  [*Zhi-Wei Sun*](https://mathoverflow.net/users/124654/zhi-wei-sun).
-/

@[expose] public section

namespace Mathoverflow504437

/-- For every integer $n>5$, there are consecutive primes $p<p'$ and positive integers $a,b$
such that $2n=p+p'+2^a+2^b$. -/
@[category research open, AMS 11]
theorem mathoverflow_504437 (n : ℕ) (hn : 5 < n) :
    ∃ p p' a b : ℕ, p.Prime ∧ p'.Prime ∧ p < p' ∧
      (∀ q : ℕ, p < q → q < p' → ¬ q.Prime) ∧
      0 < a ∧ 0 < b ∧ 2 * n = p + p' + 2 ^ a + 2 ^ b := by
  sorry

/-- The smallest admissible case: $2\cdot 6=3+5+2^1+2^1$. -/
@[category test, AMS 11]
theorem mathoverflow_504437.test_six :
    Nat.Prime 3 ∧ Nat.Prime 5 ∧ (∀ q : ℕ, 3 < q → q < 5 → ¬ q.Prime) ∧
      2 * 6 = 3 + 5 + 2 ^ 1 + 2 ^ 1 := by
  refine ⟨by norm_num, by norm_num, ?_, by norm_num⟩
  intro q h1 h2
  have : q = 4 := by omega
  subst q
  norm_num

end Mathoverflow504437
