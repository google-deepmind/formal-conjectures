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
# Mathoverflow 104598

Let $n$ be a natural number that is not prime, such that $n - 1$ is prime. Is $n$ the sum of two
primes? This is the special case of Goldbach's conjecture for even numbers that are one more than
an odd prime. The case $n = 3$ is excluded, since $3$ is not a sum of two primes.

*References:*
- [mathoverflow/104598](https://mathoverflow.net/questions/104598), asked by user
  [*Tina*](https://mathoverflow.net/users/25674/tina).
-/

@[expose] public section

namespace Mathoverflow104598

/-- Is every non-prime $n > 3$ for which $n - 1$ is prime a sum of two primes? -/
@[category research open, question, AMS 11]
theorem mathoverflow_104598 :
    ∀ n : ℕ, 3 < n → ¬ n.Prime → (n - 1).Prime →
      ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p + q = n := by
  sorry

/-- The number $3$ is not a sum of two primes. -/
@[category test, AMS 11]
theorem not_three : ¬ ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p + q = 3 := by
  rintro ⟨p, q, hp, hq, h⟩
  have := hp.two_le
  have := hq.two_le
  omega

end Mathoverflow104598
