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
# Periodic billiard paths in triangles

*References:*
- [Wikipedia: Triangular billiards](https://en.wikipedia.org/wiki/Triangular_billiards)
- R. E. Schwartz, *Obtuse triangular billiards II: one hundred degrees worth of periodic
  trajectories*, Experiment. Math. 18 (2009), 137–171.

A billiard ball modelled as a point moves in a straight line inside a triangle and reflects off
the sides with the angle of incidence equal to the angle of reflection; if it reaches a corner it
stops. A major open problem asks whether every triangle has a periodic billiard path, i.e. a path
that repeats its position and direction after finitely many reflections.

Every acute triangle has one (the orthic triangle, Fagnano 1775), and so does every right
triangle. Schwartz proved it for every triangle with all angles at most $100°$ (2009), and a
computer-assisted preprint of Tokarsky, Garber, Marinov and Moore (2018) extends this to obtuse
angles up to $112.3°$. A 2026 preprint of Forni claims the result for every polygon, but the claim
is disputed, and the problem is still regarded as open.
-/

@[expose] public section

open Set EuclideanGeometry

namespace TriangularBilliards

/-- The determinant `a₀ b₁ - a₁ b₀`. -/
def det2 (a b : ℝ²) : ℝ := a 0 * b 1 - a 1 * b 0

/-- The dot product of two plane vectors. -/
def dot2 (a b : ℝ²) : ℝ := a 0 * b 0 + a 1 * b 1

/-- The closed triangle with vertices `A`, `B`, `C`, as the convex hull of the three vertices. -/
def triangle (A B C : ℝ²) : Set ℝ² := convexHull ℝ {A, B, C}

/-- `p` lies in the relative interior of the side joining `X` and `Y`. -/
def OnSide (X Y p : ℝ²) : Prop := p ∈ openSegment ℝ X Y

/-- `p` lies on the boundary of the triangle `ABC`, but is not a vertex. -/
def OnBoundaryNotVertex (A B C p : ℝ²) : Prop :=
  OnSide A B p ∨ OnSide B C p ∨ OnSide C A p

/-- The direction of the side of the triangle `ABC` containing the boundary point `p`. -/

noncomputable def sideDir (A B C p : ℝ²) : ℝ² :=
  let _ := Classical.propDecidable
  if p ∈ openSegment ℝ A B then B - A else if p ∈ openSegment ℝ B C then C - B else A - C

/-- The reflection law at a boundary point `p` lying on a side of direction `d`: the incoming
direction `u` and the outgoing direction `v`, both normalised to unit length, have the same
component along the side, while their components across the side are opposite. -/
def Reflects (d u v : ℝ²) : Prop :=
  dot2 (‖u‖⁻¹ • u) d = dot2 (‖v‖⁻¹ • v) d ∧
  det2 d (‖u‖⁻¹ • u) = - det2 d (‖v‖⁻¹ • v)

/-- A *periodic billiard path* in the triangle `ABC` is given by `m ≥ 2` bounce points
`q 0, …, q (m - 1)` (indices taken modulo `m`), each on the boundary but not at a vertex, such
that consecutive bounce points are distinct, the segment between them lies in the triangle and is
not contained in a side, and at each bounce point the reflection law holds. -/
def HasPeriodicBilliardPath (A B C : ℝ²) : Prop :=
  ∃ m : ℕ, 2 ≤ m ∧ ∃ q : ℕ → ℝ²,
    (∀ i, OnBoundaryNotVertex A B C (q i)) ∧
    (∀ i, q i ≠ q (i + 1)) ∧
    (∀ i, segment ℝ (q i) (q (i + 1)) ⊆ triangle A B C) ∧
    (∀ i, ¬ ∃ X Y : ℝ², (X = A ∧ Y = B ∨ X = B ∧ Y = C ∨ X = C ∧ Y = A) ∧
      segment ℝ (q i) (q (i + 1)) ⊆ segment ℝ X Y) ∧
    (∀ i, Reflects (sideDir A B C (q (i + 1))) (q (i + 1) - q i) (q (i + 2) - q (i + 1))) ∧
    (∀ i, q (i + m) = q i)

/--
**Periodic billiard paths in triangles.** Every nondegenerate triangle has a periodic billiard
path.
-/
@[category research open, AMS 37 51]
theorem triangular_billiards (A B C : ℝ²) (h : ¬ Collinear ℝ {A, B, C}) :
    HasPeriodicBilliardPath A B C := by
  sorry

end TriangularBilliards
