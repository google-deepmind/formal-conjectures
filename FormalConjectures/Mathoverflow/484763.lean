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
public import FormalConjectures.Wikipedia.RamanujanTau

/-!
# Mathoverflow 484763: Reciprocals of the values of Ramanujan's tau function

Let $\tau$ be Ramanujan's tau function. Zhi-Wei Sun conjectured that the series of reciprocals
$1/\tau(n)$ converges absolutely, that this series and the series of $1/|\tau(n)|$ are
transcendental, and that all finite sums of distinct reciprocals are different.

*References:*
- [mathoverflow/484763](https://mathoverflow.net/questions/484763).
- Asked by [*Zhi-Wei Sun*](https://mathoverflow.net/users/124654/zhi-wei-sun).
- [OEIS A000594](https://oeis.org/A000594).
-/

@[expose] public section

namespace Mathoverflow484763

open RamanujanTau

/-- Conjecture 1: $\tau(n)\ne 0$ for all $n\ge 1$, the series $\sum_{n\ge 1}1/\tau(n)$ converges
absolutely, and both $\sum_{n\ge 1}1/\tau(n)$ and $\sum_{n\ge 1}1/|\tau(n)|$ are transcendental. -/
@[category research open, AMS 11]
theorem mathoverflow_484763 :
    (∀ n : ℕ, 0 < n → τ n ≠ 0) ∧
    Summable (fun n : ℕ ↦ |1 / (τ (n + 1) : ℝ)|) ∧
    Transcendental ℚ (∑' n : ℕ, 1 / (τ (n + 1) : ℝ)) ∧
    Transcendental ℚ (∑' n : ℕ, 1 / |(τ (n + 1) : ℝ)|) := by
  sorry

/-- Question 1: assuming Lehmer's conjecture that $\tau(n)\ne 0$ for all $n\ge 1$, does
$\sum_{n\ge 1}1/\tau(n)$ converge absolutely? -/
@[category research open, question, AMS 11]
theorem mathoverflow_484763.variants.conditional :
    (∀ n : ℕ, 0 < n → τ n ≠ 0) →
      Summable (fun n : ℕ ↦ |1 / (τ (n + 1) : ℝ)|) := by
  sorry

/-- Conjecture 2: the finite sums $\sum_{i\in I}1/\tau(i)$ over finite sets $I$ of positive
integers are pairwise distinct. -/
@[category research open, AMS 11]
theorem mathoverflow_484763.variants.distinct_sums :
    ∀ I J : Finset ℕ, 0 ∉ I → 0 ∉ J →
      (∑ i ∈ I, 1 / (τ i : ℚ)) = (∑ i ∈ J, 1 / (τ i : ℚ)) → I = J := by
  sorry

end Mathoverflow484763
