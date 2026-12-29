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
# Mathoverflow 521079

Let $\#n$ denote the primorial of $n$, i.e., the product of all primes $\le n$.
Is it true that for all large $n$, none of the composite numbers $\#n + k$, for
$k = 2, 3, \dots, n$, is a prime power?

*References:*
- [mathoverflow/521079](https://mathoverflow.net/questions/521079)
-/

@[expose] public section

namespace Mathoverflow521079

open BigOperators

/-- The primorial of $n$ is the product of all primes less than or equal to $n$. -/
def primorial (n : ℕ) : ℕ :=
  ∏ p ∈ (Finset.range (n + 1)).filter Nat.Prime, p

/-- For all sufficiently large $n$, none of the numbers $\#n + k$ for $k=2, 3, \dots, n$
is a prime power. -/
@[category research open, question, AMS 11]
theorem mathoverflow_521079 :
    ∃ N : ℕ, ∀ n : ℕ, N ≤ n → ∀ k : ℕ, 2 ≤ k → k ≤ n → ¬ IsPrimePow (primorial n + k) := by
  sorry

end Mathoverflow521079
