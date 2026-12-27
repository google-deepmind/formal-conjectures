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
# Mathoverflow 377237: Density of the nontrivial conjugates of Pisot numbers

A Pisot number is a real algebraic integer $\theta>1$ all of whose other Galois conjugates
have absolute value strictly less than $1$. This file asks whether the set of all nontrivial
conjugates of all Pisot numbers is dense in the closed unit disk of the complex plane.

*References:*
- [mathoverflow/377237](https://mathoverflow.net/questions/377237).
- [HS20] K. G. Hare and N. Sidorov, *Conjugates of Pisot numbers*.
  https://arxiv.org/abs/2010.01511.
- Asked by [*morphy22*](https://mathoverflow.net/users/169279/morphy22).
-/

@[expose] public section

namespace Mathoverflow377237

/-- The set of nontrivial Galois conjugates of Pisot numbers. -/
def pisotConjugates : Set ℂ :=
  {z : ℂ | ∃ θ : ℝ, IsPisot θ ∧ z ∈ (minpoly ℚ θ).aroots ℂ ∧ z ≠ (θ : ℂ)}

/-- Is the set of nontrivial conjugates of Pisot numbers dense in the closed unit disk? -/
@[category research open, question, AMS 11]
theorem mathoverflow_377237 :
    Metric.closedBall (0 : ℂ) 1 ⊆ closure pisotConjugates := by
  sorry

end Mathoverflow377237
