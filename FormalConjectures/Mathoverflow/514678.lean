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
# Mathoverflow 514678: Permutations of $\{-N, \ldots, N\}$ with square discriminants

Does there exist, for every $N$, a permutation $a_0, a_1, \ldots, a_{2N}$ of
$\{-N, \ldots, N\}$ such that $a_i^2 - 4 a_{i-1} a_{i+1}$ is a perfect square for all
$0 < i < 2N$? Equivalently, each quadratic $a_{i-1} x^2 + a_i x + a_{i+1}$ has a rational root
when its leading coefficient is nonzero. Such permutations have been found by computer for all
$N \leq 76$.

*References:*
- [mathoverflow/514678](https://mathoverflow.net/questions/514678)
-/

@[expose] public section

namespace Mathoverflow514678

/-- For every $N$, does there exist a permutation $a_0, \ldots, a_{2N}$ of $\{-N, \ldots, N\}$
such that $a_i^2 - 4 a_{i-1} a_{i+1}$ is a perfect square for all $0 < i < 2N$? -/
@[category research open, question, AMS 5 11]
theorem mathoverflow_514678 :
    ∀ N : ℕ, ∃ a : ℕ → ℤ,
      Set.BijOn a (Finset.range (2 * N + 1) : Set ℕ) (Set.Icc (-(N : ℤ)) (N : ℤ)) ∧
      ∀ i : ℕ, 0 < i → i < 2 * N → IsSquare (a i ^ 2 - 4 * a (i - 1) * a (i + 1)) := by
  sorry

end Mathoverflow514678
