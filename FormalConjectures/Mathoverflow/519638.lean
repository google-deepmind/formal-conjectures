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
# Mathoverflow 519638: Partitioning unit fractions into additive triples

The question is whether the set $\{1/n : n\ge4\}$ can be partitioned into triples satisfying
$x+y=z$. Starting at $4$ is necessary: including $1/2$ or $1/3$ makes such a partition
impossible.

*References:*
- [mathoverflow/519638](https://mathoverflow.net/questions/519638).
- Asked by [*Philip Weiss*](https://mathoverflow.net/users/477593/philip-weiss).
-/

@[expose] public section

namespace Mathoverflow519638

/-- Can $\{1/n : n\ge4\}$ be partitioned into triples $\{x,y,z\}$ satisfying $x+y=z$?
The triples are represented by their denominators. In a triple of distinct unit fractions, the
largest fraction must be the sum of the other two. -/
@[category research open, question, AMS 5 11]
theorem mathoverflow_519638 :
    ∃ P : Set (Finset ℕ),
      (∀ T ∈ P, ∃ u v w : ℕ, 4 ≤ u ∧ u < v ∧ v < w ∧ T = {u, v, w} ∧
        (1 : ℚ) / v + 1 / w = 1 / u) ∧
      (∀ T ∈ P, ∀ U ∈ P, T ≠ U → Disjoint T U) ∧
      (∀ n : ℕ, 4 ≤ n → ∃ T ∈ P, n ∈ T) := by
  sorry

end Mathoverflow519638
