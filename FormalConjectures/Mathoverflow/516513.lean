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
# Mathoverflow 516513

An odd primitive abundant number is an odd abundant number none of whose proper divisors is
abundant. Is it true that for every such $n$, the number $\frac{n+1}{2}$ is a sum of distinct
positive divisors of $n$? The source also proposes a stronger conjecture: for every
$\varepsilon > 0$ and all sufficiently large such $n$, every positive integer $k$ with
$\varepsilon n < k \le (1 - \varepsilon) n$ is a sum of distinct positive divisors of $n$.

*References:*
- [mathoverflow/516513](https://mathoverflow.net/questions/516513), asked by user
  [*G. Melfi*](https://mathoverflow.net/users/117920/g-melfi).
-/

@[expose] public section

namespace Mathoverflow516513

/-- An odd primitive abundant number. -/
def IsOddPrimitiveAbundant (n : ℕ) : Prop :=
  Odd n ∧ n.Abundant ∧ ∀ d ∈ n.properDivisors, ¬ d.Abundant

/-- $k$ is a sum of distinct positive divisors of $n$. -/
def IsSumOfDistinctDivisors (n k : ℕ) : Prop :=
  ∃ S ⊆ n.divisors, ∑ d ∈ S, d = k

/-- For every odd primitive abundant number $n$, is $\frac{n+1}{2}$ a sum of distinct positive
divisors of $n$? -/
@[category research open, question, AMS 11]
theorem mathoverflow_516513 :
    ∀ n : ℕ, IsOddPrimitiveAbundant n → IsSumOfDistinctDivisors n ((n + 1) / 2) := by
  sorry

/-- For every $\varepsilon > 0$, every sufficiently large odd primitive abundant number $n$
represents every positive integer $k$ with $\varepsilon n < k \le (1 - \varepsilon) n$ as a sum
of distinct positive divisors. -/
@[category research open, AMS 11]
theorem mathoverflow_516513.variants.strong :
    ∀ ε : ℝ, 0 < ε → ∃ M : ℕ, ∀ n : ℕ, M < n → IsOddPrimitiveAbundant n →
      ∀ k : ℕ, 0 < k → ε * n < k → (k : ℝ) ≤ (1 - ε) * n →
        IsSumOfDistinctDivisors n k := by
  sorry

end Mathoverflow516513
