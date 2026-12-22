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
density is defined as in `Wikipedia/ReinhardtConjecture`, with large balls as the exhausting
regions.

The packing density is invariant under invertible affine maps, so every ellipsoid packs as well
as the ball; the conjecture is therefore stated with a non-strict inequality.

*References:*
- [Wikipedia: Ulam's packing conjecture](https://en.wikipedia.org/wiki/Ulam%27s_packing_conjecture)
- [Wikipedia: List of unsolved problems in mathematics](https://en.wikipedia.org/wiki/List_of_unsolved_problems_in_mathematics)
- [Ga95] M. Gardner, *New Mathematical Diversions* (revised edition), MAA, 1995, p. 251.
- [Ka14] Y. Kallus, *The 3-ball is a local pessimum for packing*, Adv. Math. 264 (2014),
  355–370. [arXiv:1212.2551](https://arxiv.org/abs/1212.2551)
-/

@[expose] public section

namespace UlamsPackingConjecture

open MeasureTheory

/-- Three-dimensional Euclidean space. -/
abbrev Space := EuclideanSpace ℝ (Fin 3)

/-- A **convex body** is a compact convex set with nonempty interior. -/
def IsConvexBody (K : Set Space) : Prop :=
  Convex ℝ K ∧ IsCompact K ∧ (interior K).Nonempty

/-- The closed Euclidean ball of radius $r$ centred at the origin. -/
def euclidBall (r : ℝ) : Set Space := Metric.closedBall 0 r

/-- The closed unit ball. -/
def unitBall : Set Space := euclidBall 1

/-- $K'$ is a **congruent copy** of $K$ if $K' = \{f(x) + b \mid x \in K\}$ for a linear
isometry $f$ of space and a vector $b$. -/
def IsCongruentCopy (K K' : Set Space) : Prop :=
  ∃ f : Space ≃ₗᵢ[ℝ] Space, ∃ b : Space, K' = (fun x ↦ f x + b) '' K

/-- A **packing** is a family of convex bodies with pairwise disjoint interiors. -/
def IsPacking (P : Set (Set Space)) : Prop :=
  (∀ K' ∈ P, IsConvexBody K') ∧ P.Pairwise fun A B ↦ Disjoint (interior A) (interior B)

/-- A packing by congruent copies of $K$. -/
def IsPackingOfCopies (K : Set Space) (P : Set (Set Space)) : Prop :=
  IsPacking P ∧ ∀ K' ∈ P, IsCongruentCopy K K'

/-- The fraction of the ball $B_r$ covered by $P$, in $[0, \infty]$. -/
noncomputable def packingRatio (P : Set (Set Space)) (r : ℝ) : ENNReal :=
  (∑' K' : P, volume ((K' : Set Space) ∩ euclidBall r)) / volume (euclidBall r)

/-- The upper density of a packing, the $\limsup$ of `packingRatio P r` as $r \to \infty$. -/
noncomputable def upperDensity (P : Set (Set Space)) : ENNReal :=
  Filter.limsup (packingRatio P) Filter.atTop

/-- The lower density of a packing, the $\liminf$ of `packingRatio P r` as $r \to \infty$. -/
noncomputable def lowerDensity (P : Set (Set Space)) : ENNReal :=
  Filter.liminf (packingRatio P) Filter.atTop

/-- The density of $P$ exists if the upper density is finite and equals the lower density. -/
def HasDensity (P : Set (Set Space)) : Prop :=
  upperDensity P ≠ ⊤ ∧ upperDensity P = lowerDensity P

/-- The density $\delta(K, P)$ of a packing. It is meaningful when `HasDensity P` holds. -/
noncomputable def packingDensity (P : Set (Set Space)) : ℝ :=
  (upperDensity P).toReal

/-- The **optimal packing density** $\delta(K)$: the supremum of $\delta(K, P)$ over the packings
$P$ by congruent copies of $K$ whose density exists. -/
noncomputable def optimalPackingDensity (K : Set Space) : ℝ :=
  sSup {d | ∃ P, IsPackingOfCopies K P ∧ HasDensity P ∧ packingDensity P = d}

/-- The origin lies in the unit ball. -/
@[category test, AMS 52]
theorem zero_mem_unitBall : (0 : Space) ∈ unitBall := by
  simp [unitBall, euclidBall]

/-- The unit ball is a convex body. -/
@[category test, AMS 52]
theorem isConvexBody_unitBall : IsConvexBody unitBall :=
  ⟨convex_closedBall 0 1, isCompact_closedBall 0 1,
    ⟨0, interior_maximal Metric.ball_subset_closedBall Metric.isOpen_ball
      (Metric.mem_ball_self one_pos)⟩⟩

/-- Every set is a congruent copy of itself. -/
@[category test, AMS 52]
theorem isCongruentCopy_self (K : Set Space) : IsCongruentCopy K K :=
  ⟨LinearIsometryEquiv.refl ℝ Space, 0, by simp⟩

/-- A single copy of a convex body is a packing of that body. -/
@[category test, AMS 52]
theorem isPackingOfCopies_singleton {K : Set Space} (hK : IsConvexBody K) :
    IsPackingOfCopies K {K} :=
  ⟨⟨fun K' hK' ↦ by rw [Set.mem_singleton_iff.1 hK']; exact hK, Set.pairwise_singleton _ _⟩,
    fun K' hK' ↦ by rw [Set.mem_singleton_iff.1 hK']; exact isCongruentCopy_self K⟩

/--
**Ulam's packing conjecture.** Every convex body $K$ in three-dimensional space has optimal
packing density at least that of the ball: the ball is the convex body that is hardest to pack.
-/
@[category research open, AMS 52]
theorem ulam_packing_conjecture (K : Set Space) (hK : IsConvexBody K) :
    optimalPackingDensity unitBall ≤ optimalPackingDensity K := by
  sorry

end UlamsPackingConjecture
