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
# Mathoverflow 245115: Mersenne numbers with small Carmichael function

Let $\lambda$ be the Carmichael function. This file asks whether
$\lambda(2^n-1)=2^{o(n)}$ along an infinite set of positive integers $n$. Equivalently, there
is an infinite set $A$ of positive integers such that, for every $\varepsilon>0$,
$\lambda(2^n-1)\le 2^{\varepsilon n}$ for all sufficiently large $n\in A$.

*References:*
- [mathoverflow/245115](https://mathoverflow.net/questions/245115).
- [Wikipedia, Carmichael function](https://en.wikipedia.org/wiki/Carmichael_function).
- Asked by *user40023*.
-/

@[expose] public section

namespace Mathoverflow245115

/-- Is there an infinite set of positive integers $n$ along which the Carmichael function
satisfies $\lambda(2^n-1)=2^{o(n)}$? -/
@[category research open, question, AMS 11]
theorem mathoverflow_245115 :
    ∃ A : Set ℕ, A.Infinite ∧ (∀ n ∈ A, 0 < n) ∧
      ∀ ε : ℝ, 0 < ε → ∃ N : ℕ, ∀ n ∈ A, N ≤ n →
        (ArithmeticFunction.carmichael (2 ^ n - 1) : ℝ) ≤ (2 : ℝ) ^ (ε * (n : ℝ)) := by
  sorry

end Mathoverflow245115
