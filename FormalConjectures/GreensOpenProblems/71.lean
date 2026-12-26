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
# Ben Green's Open Problem 71

*References:*
- [Ben Green's Open Problem 71](https://people.maths.ox.ac.uk/greenbj/papers/open-problems.pdf#section.10 Problem 71)
-/

@[expose] public section

namespace Green71

/--
Let $A \subseteq \mathbb{R}^2$ be a set of $n$ points. Suppose that $A$ contains at least
$c n^2$ collinear 4-tuples (4-element subsets lying on a line), for a fixed $c > 0$. Must $A$
contain 5 points on a line?

The statement is formalised for every fixed $c > 0$, with $n$ large enough.
Green's comments note a construction of Solymosi and Stojaković with
$e^{-c\sqrt{\log n}} n^2$ collinear 4-tuples and no 5 points on a line.
-/
@[category research open, question, AMS 5 52]
theorem green_71 : ∀ c > (0 : ℝ), ∃ n₀ : ℕ, ∀ A : Finset (EuclideanSpace ℝ (Fin 2)),
    n₀ ≤ A.card →
    c * (A.card : ℝ) ^ 2 ≤
      ({S : Finset (EuclideanSpace ℝ (Fin 2)) |
        S ⊆ A ∧ S.card = 4 ∧ Collinear ℝ (S : Set (EuclideanSpace ℝ (Fin 2)))}.ncard : ℝ) →
    ∃ B ⊆ A, B.card = 5 ∧ Collinear ℝ (B : Set (EuclideanSpace ℝ (Fin 2))) := by
  sorry

end Green71
