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
# Ben Green's Open Problem 61

*Reference:* [Ben Green's Open Problem 61](https://people.maths.ox.ac.uk/greenbj/papers/open-problems.pdf#section.8)

This problem was originally considered by Erdős and Newman.
[MathOverflow 473086](https://mathoverflow.net/questions/473086), asked by
[*Curious*](https://mathoverflow.net/users/529553/curious), asks the same question for sets of
integers, allowing negative elements.
-/

@[expose] public section

open scoped Pointwise Topology
open Filter

namespace Green61
-- TODO(Paul-Lez): add the other two results
/--
Suppose that $A + A$ contains the first $n$ squares. Is $|A| \geq n^{1 - o(1)}$?

It is known that necessarily $|A| \geq n^{2/3 - o(1)}$, whilst in the other direction there do
exist such $A$ with $|A| \ll_C n / \log^C n$ for any $C$.
-/
@[category research open, question, AMS 11]
theorem green_61 :
    ∃ f : ℕ → ℝ, Tendsto f atTop (𝓝 0) ∧
      ∀ n : ℕ, n ≥ 1 → ∀ (A : Finset ℕ),
        (Finset.Icc 1 n).image (· ^ 2) ⊆ A + A →
          (n : ℝ) ^ (1 - f n) ≤ A.card := by
  sorry

/-- [MathOverflow 473086](https://mathoverflow.net/questions/473086):
is it true that for every $\varepsilon > 0$, for all sufficiently large $n$, every finite
set $A$ of integers such that $A + A$ contains $1^2, \ldots, n^2$ has more than
$n^{1-\varepsilon}$ elements? -/
@[category research open, question, AMS 5 11]
theorem green_61.variants.integers :
    ∀ ε : ℝ, 0 < ε → ∃ N : ℕ, ∀ n : ℕ, N ≤ n →
      ∀ A : Finset ℤ,
        (∀ k : ℕ, 1 ≤ k → k ≤ n → (k : ℤ) ^ 2 ∈ A + A) →
          (n : ℝ) ^ (1 - ε) < (A.card : ℝ) := by
  sorry

end Green61
