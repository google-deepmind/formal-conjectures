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
# OEIS A330076

Let $d(k)$ be the number of divisors of $k$, and let $1 = d_1 < d_2 < \dots < d_{d(k)} = k$
be the divisors of $k$ in increasing order. Define $H(k) = \sum_{1 \leq i < j \leq d(k)} \frac{1}{d_j - d_i}$.
Erdős and Nicolas conjectured that the set $\{k \in \mathbb{N} : H(k) > d(k)\}$ is finite
and contains exactly 14 terms.

*References:*
- [OEIS A330076](https://oeis.org/A330076)
-/

@[expose] public section

namespace OeisA330076

/-- The sum $H(k) = \sum_{1 \leq i < j \leq d(k)} \frac{1}{d_j - d_i}$ over pairs of divisors of $k$. -/
def H (k : ℕ) : ℚ :=
  ∑ d₁ ∈ k.divisors, ∑ d₂ ∈ k.divisors, if d₁ < d₂ then 1 / ((d₂ : ℚ) - (d₁ : ℚ)) else 0

/-- Conjecture: The set of $k$ such that $H(k) > d(k)$ is finite. -/
@[category research open, AMS 11]
theorem oeis_A330076_finite :
    Set.Finite {k : ℕ | (k.divisors.card : ℚ) < H k} := by
  sorry

/-- Test: $1$ is not in the set because $H(1) = 0$ and $d(1) = 1$. -/
@[category test, AMS 11]
theorem example_one_not_in_set : ¬ (((Nat.divisors 1).card : ℚ) < H 1) := by
  decide +kernel

/-- Test: $12$ is in the set. -/
@[category test, AMS 11]
theorem example_twelve_in_set : (((Nat.divisors 12).card : ℚ) < H 12) := by
  decide +kernel

end OeisA330076
