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
# Mathoverflow 519616: Density of integers for which the predecessor is a sum of distinct divisors

Let $\mathcal S$ be the set of positive integers $n$ such that $n-1$ is a sum of distinct
positive divisors of $n$. This set contains the practical numbers, which have density zero, and
is contained in the set of $n$ with $\sigma(n)\ge 2n-1$. The question asks about the asymptotic
density of $\mathcal S$.

*References:*
- [mathoverflow/519616](https://mathoverflow.net/questions/519616).
- Asked by [*G. Melfi*](https://mathoverflow.net/users/117920/g-melfi).
-/

@[expose] public section

namespace Mathoverflow519616

/-- Positive integers $n$ for which $n-1$ is a sum of distinct positive divisors of $n$. -/
def S : Set ℕ :=
  {n : ℕ | 0 < n ∧ ∃ s ⊆ n.divisors, ∑ d ∈ s, d = n - 1}

/-- Does $\mathcal S$ have positive lower asymptotic density? -/
@[category research open, question, AMS 11]
theorem mathoverflow_519616 : 0 < S.lowerDensity := by
  sorry

/-- Does $\mathcal S$ have asymptotic density zero? -/
@[category research open, question, AMS 11]
theorem mathoverflow_519616.variants.zero_density : S.HasDensity 0 := by
  sorry

end Mathoverflow519616
