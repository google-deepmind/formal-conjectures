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
# Mathoverflow 316142: A lower bound for the number of weighted sums of distinct elements

Zhi-Wei Sun conjectured a lower bound for the number of distinct values of
$\sum_{k=1}^{n} k a_k$, where $a_1,\ldots,a_n$ are distinct elements of a finite subset of a
field.

*References:*
- [mathoverflow/316142](https://mathoverflow.net/questions/316142).
- Asked by [*Zhi-Wei Sun*](https://mathoverflow.net/users/124654/zhi-wei-sun).
- [OEIS A126972](https://oeis.org/A126972).
-/

@[expose] public section

namespace Mathoverflow316142

/-- The set of sums $\sum_{k=1}^{n} k a_k$ over tuples of distinct elements
$a_1,\ldots,a_n$ of $A$. -/
def weightedSums {F : Type*} [Field F] (n : ℕ) (A : Finset F) : Set F :=
  {s | ∃ a : Fin n → F, Function.Injective a ∧ (∀ k, a k ∈ A) ∧
    s = ∑ k : Fin n, ((k.val + 1 : ℕ) : F) * a k}

/-- The conjectured lower bound $(|A|-n)\frac{n(n+1)}{2}+\frac{n(n^2-1)}{6}+1$, before taking
the characteristic into account. -/
def lowerBound (n : ℕ) (a : ℕ) : ℚ :=
  ((a : ℚ) - n) * ((n : ℚ) * (n + 1) / 2) + (n : ℚ) * ((n : ℚ) ^ 2 - 1) / 6 + 1

/-- Let $n$ be a positive integer and $F$ a field whose characteristic is zero or greater than
$n+1$. For every finite $A\subseteq F$ with $|A|\ge n+\delta_{n,3}$, is the number of weighted
sums at least the minimum of the characteristic of $F$ (taken as $+\infty$ in characteristic
zero) and $(|A|-n)\frac{n(n+1)}{2}+\frac{n(n^2-1)}{6}+1$? -/
@[category research open, question, AMS 5 11]
theorem mathoverflow_316142 :
    ∀ (n : ℕ), 0 < n → ∀ (F : Type) [Field F],
      (ringChar F = 0 ∨ n + 1 < ringChar F) →
      ∀ A : Finset F, n + (if n = 3 then 1 else 0) ≤ A.card →
        if ringChar F = 0 then
          lowerBound n A.card ≤ ((weightedSums n A).ncard : ℚ)
        else
          min (ringChar F : ℚ) (lowerBound n A.card) ≤ ((weightedSums n A).ncard : ℚ) := by
  sorry

end Mathoverflow316142
