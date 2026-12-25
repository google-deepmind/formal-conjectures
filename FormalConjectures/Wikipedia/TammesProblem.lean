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
# The Tammes problem

The *Tammes problem*, posed by the botanist P. M. L. Tammes in 1930, asks how to place $n$ points
on the unit sphere in $\mathbb{R}^3$ so that the smallest distance between any two of them is as
large as possible. Equivalently, it asks for the largest radius such that $n$ equal spherical caps
of that radius can be placed on the sphere without overlapping.

The optimal configurations and the optimal separation are known for $2 \leq n \leq 14$ and for
$n = 24$, but are open in general.

*References:*
- [Wikipedia: Tammes problem](https://en.wikipedia.org/wiki/Tammes_problem)
- [Wikipedia: List of unsolved problems in mathematics](https://en.wikipedia.org/wiki/List_of_unsolved_problems_in_mathematics)
- P. M. L. Tammes, *On the origin of number and arrangement of the places of exit on the surface of
  pollen-grains*, Recueil des travaux botaniques néerlandais 27 (1930), 1–84.
- O. R. Musin and A. S. Tarasov, *The Tammes problem for $N = 14$*, Experimental Mathematics 24
  (2015), 460–468.
-/

@[expose] public section

open scoped EuclideanGeometry

namespace TammesProblem

/-- A finite set of points on the unit sphere in $\mathbb{R}^3$ whose points are pairwise at
least `d` apart. -/
def IsSphericalConfiguration (P : Finset ℝ³) (d : ℝ) : Prop :=
  (∀ p ∈ P, ‖p‖ = 1) ∧ ∀ x ∈ P, ∀ y ∈ P, x ≠ y → d ≤ dist x y

/-- The largest minimum distance achievable by `n` points on the unit sphere. -/
noncomputable def tammesSeparation (n : ℕ) : ℝ :=
  sSup {d : ℝ | ∃ P : Finset ℝ³, P.card = n ∧ IsSphericalConfiguration P d}

/-- The answer to the Tammes problem. -/
def tammes_problem.answer : ℕ → ℝ := sorry

/--
**The Tammes problem.** What is the largest minimum distance between two of $n$ points placed on
the unit sphere in $\mathbb{R}^3$?
-/
@[category research open, question value, AMS 52]
theorem tammes_problem (n : ℕ) (hn : 2 ≤ n) :
    tammesSeparation n = tammes_problem.answer n := by
  sorry

/-- For $n = 2$, the optimal configuration consists of two antipodal points at distance $2$. -/
@[category test, AMS 52]
theorem tammesSeparation_two : tammesSeparation 2 = 2 := by
  sorry

/-- For $n = 3$, the optimal configuration is an equilateral triangle on a great circle with side
length $\sqrt{3}$. -/
@[category test, AMS 52]
theorem tammesSeparation_three : tammesSeparation 3 = Real.sqrt 3 := by
  sorry

/-- For $n = 4$, the optimal configuration is a regular tetrahedron inscribed in the unit sphere
with edge length $\sqrt{8/3}$. -/
@[category test, AMS 52]
theorem tammesSeparation_four : tammesSeparation 4 = Real.sqrt (8 / 3) := by
  sorry

end TammesProblem
