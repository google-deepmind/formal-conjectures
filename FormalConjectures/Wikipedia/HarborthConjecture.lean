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
# Harborth's conjecture

Harborth's conjecture states that every planar graph has a planar drawing in which every edge is
a straight segment of integer length. Such a drawing is also called an *integral Fáry embedding*.
If true, the conjecture strengthens Fáry's theorem, which says that every planar graph has a
planar straight-line drawing.

A stronger variant, posed by Kleber (2008), asks in addition that all vertex coordinates be
integers.

*References:*
- [Wikipedia](https://en.wikipedia.org/wiki/Harborth%27s_conjecture) (attributing the original
  publication to Harborth, Kemnitz, Möller, and Süssenbach, 1987)
- [Formal Conjectures issue #104](https://github.com/google-deepmind/formal-conjectures/issues/104)
- [KH01] A. Kemnitz and H. Harborth, *Plane integral drawings of planar graphs*,
  [Discrete Mathematics **236** (2001), 191–195](https://doi.org/10.1016/S0012-365X(00)00442-8).
-/

@[expose] public section

open Set EuclideanGeometry SimpleGraph

namespace HarborthConjecture

variable {V : Type*}

/-- A drawing has *integer edge lengths* if the distance between the endpoints of every edge is a
natural number. -/
def HasIntegerEdgeLengths (G : SimpleGraph V) (f : V → ℝ²) : Prop :=
  ∀ ⦃u v : V⦄, G.Adj u v → ∃ n : ℕ, dist (f u) (f v) = n

/-- A drawing has *integer coordinates* if both coordinates of every vertex are integers. -/
def HasIntegerCoordinates (f : V → ℝ²) : Prop :=
  ∀ v, ∃ a b : ℤ, f v = !₂[(a : ℝ), (b : ℝ)]

/--
**Harborth's conjecture.** Every finite planar graph has a planar straight-line drawing in which
every edge has integer length.
-/
@[category research open, AMS 5 52]
theorem harborth_conjecture {V : Type} [Fintype V] (G : SimpleGraph V) (hG : G.IsPlanar) :
    ∃ f : V → ℝ², G.IsPlanarStraightLineDrawing f ∧ HasIntegerEdgeLengths G f := by
  sorry

/--
**Kleber's strengthening (2008).** Every finite planar graph has a planar straight-line drawing in
which every edge has integer length and every vertex has integer coordinates.
-/
@[category research open, AMS 5 52]
theorem harborth_conjecture.variants.integer_coordinates {V : Type} [Fintype V]
    (G : SimpleGraph V) (hG : G.IsPlanar) :
    ∃ f : V → ℝ², G.IsPlanarStraightLineDrawing f ∧ HasIntegerEdgeLengths G f ∧
      HasIntegerCoordinates f := by
  sorry

/-! ### Sanity checks -/

/-- The placement of $K_3$ as the $3$-$4$-$5$ right triangle. -/
def triangle : Fin 3 → ℝ² := ![!₂[0, 0], !₂[4, 0], !₂[0, 3]]

/-- The placement of $K_4$ as the $3$-$4$-$5$ right triangle with its circumcenter $(2, 3/2)$. -/
noncomputable def tetrahedron : Fin 4 → ℝ² := ![!₂[0, 0], !₂[4, 0], !₂[0, 3], !₂[2, 3 / 2]]

/-- The edge lengths of the $3$-$4$-$5$ triangle are $3$, $4$, $5$, and its circumradius is
$5/2$. -/
@[category test, AMS 5 52]
theorem triangle_dist :
    dist (triangle 0) (triangle 1) = 4 ∧ dist (triangle 0) (triangle 2) = 3 ∧
      dist (triangle 1) (triangle 2) = 5 ∧ dist (tetrahedron 3) (tetrahedron 1) = 5 / 2 := by
  refine ⟨?_, ?_, ?_, ?_⟩ <;>
    simp [triangle, tetrahedron, EuclideanSpace.dist_eq, Fin.sum_univ_two] <;>
    norm_num [Real.dist_eq]

/-- The $3$-$4$-$5$ triangle is a planar straight-line drawing of $K_3$ with integer edge
lengths. -/
@[category test, AMS 5 52]
theorem k3_integral_drawing :
    (⊤ : SimpleGraph (Fin 3)).IsPlanarStraightLineDrawing triangle ∧
      HasIntegerEdgeLengths (⊤ : SimpleGraph (Fin 3)) triangle := by
  refine ⟨isPlanarStraightLineDrawing_top_fin3, ?_⟩
  intro u v huv
  fin_cases u <;> fin_cases v <;>
    simp [triangle, EuclideanSpace.dist_eq, Fin.sum_univ_two]
  case «0».«1» => exact ⟨4, by norm_num⟩
  case «1».«0» => exact ⟨4, by norm_num⟩
  case «0».«2» => exact ⟨3, by norm_num⟩
  case «2».«0» => exact ⟨3, by norm_num⟩
  case «1».«2» => exact ⟨5, by norm_num⟩
  case «2».«1» => exact ⟨5, by norm_num⟩
  all_goals exact absurd rfl huv.ne

end HarborthConjecture
