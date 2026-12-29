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
# Ulam's packing conjecture

Ulam's packing conjecture, communicated by Stanisław Ulam to Martin Gardner in 1972, says that
among all convex bodies in three-dimensional space, the ball is the hardest to pack: the optimal
packing density of congruent copies of any convex body $K \subset \mathbb{R}^3$ is at least the
optimal packing density of the ball, which by the Kepler conjecture (Hales, 1998) equals
$\pi / \sqrt{18} \approx 0.7405$.

Points of space are `EuclideanSpace ℝ (Fin 3)` and volumes are Lebesgue measure. The packing
definitions are shared with `Wikipedia/ReinhardtConjecture` via
`FormalConjecturesForMathlib.Geometry.Packing`, using large Euclidean balls as the exhausting
regions.

Note that optimal packing density is **not** affine invariant when congruent copies may be rotated:
while an affine image of a sphere lattice packing gives an ellipsoid packing of the same density,
Donev et al. [Do04] constructed periodic packings of congruent ellipsoids with density
$\approx 0.7707$, strictly exceeding the sphere optimum. The conjecture is stated with a
non-strict inequality because $K$ ranges over all convex bodies, including balls themselves.

*References:*
- [Wikipedia: Ulam's packing conjecture](https://en.wikipedia.org/wiki/Ulam%27s_packing_conjecture)
- [Wikipedia: List of unsolved problems in mathematics](https://en.wikipedia.org/wiki/List_of_unsolved_problems_in_mathematics)
- [Ga95] M. Gardner, *New Mathematical Diversions* (revised edition), MAA, 1995, p. 251.
- [Do04] A. Donev, F. H. Stillinger, P. M. Chaikin, and S. Torquato, *Unusually dense crystal
  packings of ellipsoids*, Phys. Rev. Lett. 92 (2004), 255506.
  [DOI](https://doi.org/10.1103/PhysRevLett.92.255506)
- [Ka14] Y. Kallus, *The 3-ball is a local pessimum for packing*, Adv. Math. 264 (2014),
  355–370. [arXiv:1212.2551](https://arxiv.org/abs/1212.2551)
-/

@[expose] public section

namespace UlamsPackingConjecture

open EuclideanPacking

/-- Three-dimensional Euclidean space. -/
abbrev Space := EuclideanSpace ℝ (Fin 3)

/-- The closed unit ball in $\mathbb{R}^3$. -/
noncomputable def unitBall : Set Space := Metric.closedBall 0 1

/-- The origin lies in the unit ball. -/
@[category test, AMS 52]
theorem zero_mem_unitBall : (0 : Space) ∈ unitBall := by
  simp [unitBall]

/-- The unit ball is a convex body. -/
@[category test, AMS 52]
theorem isConvexBody_unitBall : IsConvexBody unitBall :=
  isConvexBody_closedBall one_pos

/--
**Ulam's packing conjecture.** Every convex body $K$ in three-dimensional space has optimal
packing density at least that of the ball: the ball is the convex body that is hardest to pack.
-/
@[category research open, AMS 52]
theorem ulam_packing_conjecture (K : Set Space) (hK : IsConvexBody K) :
    optimalPackingDensity unitBall ≤ optimalPackingDensity K := by
  sorry

end UlamsPackingConjecture
