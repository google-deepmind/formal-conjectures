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
# Mathoverflow 509825: Primes $an + b$ and $bn + a$ with $a, b < n$

For a given integer $n > 2$, do there always exist positive integers $a, b < n$ such that both
$an + b$ and $bn + a$ are primes and $(a, b) \neq (1, 1)$? The question is motivated by
non-trivial permutable primes in base $n$. It has been checked for $2 < n \leq 5 \cdot 10^6$.
Comments on the thread settle weaker forms: without the bound $a, b < n$ the claim is proved
unconditionally via the prime number theorem for arithmetic progressions, whereas weakening
$a, b < n$ to $\min\{a, b\} < n$ gives a claim that follows from Schinzel's Hypothesis H.
Unconditionally, there are infinitely many $n$ for which such $a, b < n$ exist.

*References:*
- [mathoverflow/509825](https://mathoverflow.net/questions/509825)
-/

@[expose] public section

namespace Mathoverflow509825

/-- For every integer $n > 2$, do there exist positive integers $a, b < n$ with
$(a, b) \neq (1, 1)$ such that $an + b$ and $bn + a$ are both prime? -/
@[category research open, question, AMS 11]
theorem mathoverflow_509825 :
    ∀ n : ℕ, 2 < n → ∃ a b : ℕ, 0 < a ∧ 0 < b ∧ a < n ∧ b < n ∧ (a ≠ 1 ∨ b ≠ 1) ∧
      Nat.Prime (a * n + b) ∧ Nat.Prime (b * n + a) := by
  sorry

end Mathoverflow509825
