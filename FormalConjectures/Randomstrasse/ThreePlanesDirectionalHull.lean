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
# Directionally convex hulls for three planes

The specific form of Problem 34 of Randomstrasse 101: for directions given by three distinct
planes in $\mathbb R^3$ intersecting in a common line, some finite set has a non-semialgebraic
directionally convex hull.

*References:*
- [C. Meroni, *Directional Convexity*](https://randomstrasse101.math.ethz.ch/posts/DirectionalConvexity/).
- [C. Meroni and B. Raiță, *Semialgebraic rank-one convex hulls:
  2×2 triangular matrices and beyond*](https://arxiv.org/abs/2509.07541).
-/

@[expose] public section

namespace ThreePlanesDirectionalHull

/-- The directionally convex hull of a finite set $K$: the points $x$ such that
$f(x) \le \max_{y \in K} f(y)$ for every function $f$ that is convex along all lines
with direction in $D$. -/
def directionalHull (D : Set (Fin 3 → ℝ)) (K : Finset (Fin 3 → ℝ)) : Set (Fin 3 → ℝ) :=
  {x | ∀ f : (Fin 3 → ℝ) → ℝ,
    (∀ x v : Fin 3 → ℝ, v ∈ D → ConvexOn ℝ Set.univ (fun t : ℝ => f (x + t • v))) →
      ∃ y ∈ K, f x ≤ f y}

/--
**Randomstrasse 101, Conjecture 34 (three planes).** Let $D \subset \mathbb R^3$ be the union
of three distinct planes which all intersect in a common line. Then there exists a finite set
whose $D$-convex hull is not semialgebraic.

This is the concrete strengthening stated immediately after the general existence conjecture.
-/
@[category research open, AMS 14 52]
theorem three_planes_directional_hull :
    ∀ (P : Fin 3 → Submodule ℝ (Fin 3 → ℝ)) (L : Submodule ℝ (Fin 3 → ℝ)),
      (∀ i, Module.finrank ℝ (P i) = 2) → Function.Injective P →
      Module.finrank ℝ L = 1 → (∀ i j, i ≠ j → P i ⊓ P j = L) →
      ∃ K : Finset (Fin 3 → ℝ), K.Nonempty ∧
        ¬ IsSemialgebraic (directionalHull (⋃ i, (P i : Set (Fin 3 → ℝ))) K) := by
  sorry

end ThreePlanesDirectionalHull
