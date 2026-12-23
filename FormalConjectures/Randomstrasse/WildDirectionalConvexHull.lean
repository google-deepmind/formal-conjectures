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
# Wild directionally convex hulls

Conjecture 34 of Randomstrasse 101 concerns the functional hull of finitely many
points. The direction set is a cone under multiplication by nonnegative scalars.

*References:*
- [C. Meroni, *Directional Convexity*](https://randomstrasse101.math.ethz.ch/posts/DirectionalConvexity/).
- [C. Meroni and B. Raiță, *Semialgebraic rank-one convex hulls:
  2×2 triangular matrices and beyond*](https://arxiv.org/abs/2509.07541).
-/

@[expose] public section

namespace WildDirectionalConvexHull

/-- A function is convex on every affine line with direction in $D$. -/
def DirectionallyConvex {d : ℕ} (D : Set (Fin d → ℝ)) (f : (Fin d → ℝ) → ℝ) : Prop :=
  ∀ (x : Fin d → ℝ), ∀ v ∈ D, ConvexOn ℝ Set.univ (fun t : ℝ => f (x + t • v))

/-- The functional hull of $K$. For nonempty finite $K$, being dominated at
some point of $K$ is equivalent to being bounded by the maximum over $K$. -/
def hull {d : ℕ} (D : Set (Fin d → ℝ)) (K : Finset (Fin d → ℝ)) : Set (Fin d → ℝ) :=
  {x | ∀ f : (Fin d → ℝ) → ℝ, DirectionallyConvex D f → ∃ y ∈ K, f x ≤ f y}

/-- **Randomstrasse 101, Conjecture 34.** There is a direction cone and a finite
nonempty point set whose functional directionally convex hull is not semialgebraic. -/
@[category research open, AMS 14 52]
theorem wild_directional_convex_hull :
    ∃ (d : ℕ) (D : Set (Fin d → ℝ)) (K : Finset (Fin d → ℝ)),
      (∀ v ∈ D, ∀ t : ℝ, 0 ≤ t → t • v ∈ D) ∧ K.Nonempty ∧
        ¬ Set.IsSemialgebraic (hull D K) := by
  sorry

/-- Every original point belongs to the functional hull, for every direction set. -/
@[category test, AMS 52]
theorem wild_directional_convex_hull.test.subset_hull {d : ℕ} (D : Set (Fin d → ℝ))
    (K : Finset (Fin d → ℝ)) : (↑K : Set (Fin d → ℝ)) ⊆ hull D K := by
  intro x hx f _
  exact ⟨x, hx, le_rfl⟩

/-- With no directions every function is admissible, so the hull is exactly the input. -/
@[category test, AMS 52]
theorem wild_directional_convex_hull.test.empty_directions {d : ℕ}
    (K : Finset (Fin d → ℝ)) : hull ∅ K = (↑K : Set (Fin d → ℝ)) := by
  classical
  apply Set.Subset.antisymm _ (wild_directional_convex_hull.test.subset_hull ∅ K)
  intro x hx
  by_contra h
  change x ∉ K at h
  obtain ⟨y, hy, hxy⟩ := hx (fun z => if z ∈ K then 0 else 1)
    (by simp [DirectionallyConvex])
  simp [h, hy] at hxy
  exact (not_le_of_gt (zero_lt_one : (0 : ℝ) < 1)) hxy

end WildDirectionalConvexHull
