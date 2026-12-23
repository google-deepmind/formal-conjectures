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
# Odd cubical polytopes in dimensions 5 and 7

A convex polytope is cubical when every facet is combinatorially a cube. Cubical polytopes with an
odd number of facets exist in dimensions 3 and 4, and do not exist in dimensions 6, 8, 9, and 10.
Existence in dimensions 5 and 7 remains open.

*References:*
* Polytope Wiki, *Cubical polytope*, https://polytope.miraheze.org/wiki/Cubical_polytope.
* A. Schwartz and G. M. Ziegler, *Construction techniques for cubical complexes, odd cubical
  4-polytopes, and prescribed dual manifolds*, Experimental Mathematics 13 (2004), 385–413.
* E. K. Babson and C. Chan, *Counting faces of cubical spheres modulo two*, Discrete Mathematics
  212 (2000), 169–183.
-/

@[expose] public section

namespace OddCubicalPolytopes

/-- Euclidean space of dimension `d`. -/
abbrev Point (d : ℕ) := Fin d → ℝ

/-- The standard pairing used to write hyperplanes. -/
def dot {d : ℕ} (a x : Point d) : ℝ :=
  ∑ i, a i * x i

/-- A convex `d`-polytope is the convex hull of a finite set and has affine dimension `d`. -/
def IsConvexPolytope (d : ℕ) (P : Set (Point d)) : Prop :=
  (∃ V : Finset (Point d), P = convexHull ℝ (V : Set (Point d))) ∧
    Module.finrank ℝ (vectorSpan ℝ P) = d

/-- A supporting hyperplane meets the polytope and leaves it in one closed half-space. -/
def IsSupportingHyperplane {d : ℕ} (P : Set (Point d)) (a : Point d) (b : ℝ) : Prop :=
  a ≠ 0 ∧ (∀ x ∈ P, dot a x ≤ b) ∧ ∃ x ∈ P, dot a x = b

/-- A face is the intersection of the polytope with a supporting hyperplane. -/
def IsFace {d : ℕ} (P F : Set (Point d)) : Prop :=
  ∃ a b, IsSupportingHyperplane P a b ∧ F = P ∩ {x | dot a x = b}

/-- A facet is a face of codimension one. -/
def IsFacet (d : ℕ) (P F : Set (Point d)) : Prop :=
  IsFace P F ∧ Module.finrank ℝ (vectorSpan ℝ F) + 1 = d

/-- The number of facets. -/
noncomputable def facetCount (d : ℕ) (P : Set (Point d)) : ℕ :=
  Nat.card {F : Set (Point d) // IsFacet d P F}

/-- The standard cube `[0,1]^k`. -/
def stdCube (k : ℕ) : Set (Point k) :=
  {x | ∀ i, 0 ≤ x i ∧ x i ≤ 1}

/-- A face of the standard cube, obtained by fixing some coordinates to `0` or `1`. -/
def IsCubeFace (k : ℕ) (C : Set (Point k)) : Prop :=
  ∃ s : Fin k → Option Bool,
    C = {x | (∀ i, 0 ≤ x i ∧ x i ≤ 1) ∧
      ∀ i, (s i = none) ∨ (s i = some false ∧ x i = 0) ∨ (s i = some true ∧ x i = 1)}

/-- Faces of a facet are the faces of the ambient polytope that lie in the facet. -/
def IsFaceOfFacet {d : ℕ} (P F G : Set (Point d)) : Prop :=
  IsFace P G ∧ G ⊆ F

/-- A facet is combinatorially a cube when its face poset is isomorphic to that of a cube. -/
def IsCombinatorialCube (d : ℕ) (P F : Set (Point d)) : Prop :=
  ∃ φ : {G : Set (Point d) // IsFaceOfFacet P F G} ≃ {C : Set (Point (d - 1)) // IsCubeFace (d - 1) C},
    ∀ A B, A.1 ⊆ B.1 ↔ (φ A).1 ⊆ (φ B).1

/-- A convex polytope is cubical when every facet is combinatorially a cube. -/
def IsCubical (d : ℕ) (P : Set (Point d)) : Prop :=
  IsConvexPolytope d P ∧ ∀ F, IsFacet d P F → IsCombinatorialCube d P F

/-- There is a cubical `d`-polytope with an odd number of facets. -/
def HasOddCubicalPolytope (d : ℕ) : Prop :=
  ∃ P : Set (Point d), IsCubical d P ∧ Odd (facetCount d P)

/--
**Odd cubical 5-polytopes.**

Does there exist a cubical 5-polytope with an odd number of facets?
-/
@[category research open, question, AMS 52]
theorem odd_cubical_polytope_dim5 : HasOddCubicalPolytope 5 := by
  sorry

/--
**Odd cubical 7-polytopes.**

Does there exist a cubical 7-polytope with an odd number of facets?
-/
@[category research open, question, AMS 52]
theorem odd_cubical_polytope_dim7 : HasOddCubicalPolytope 7 := by
  sorry

/-- The convex hull of a finite set is convex. -/
@[category test, AMS 52]
theorem finite_convexHull_convex {d : ℕ} (V : Finset (Point d)) :
    Convex ℝ (convexHull ℝ (V : Set (Point d))) :=
  convex_convexHull ℝ _

/-- The standard cube is convex. -/
@[category test, AMS 52]
theorem stdCube_convex (k : ℕ) : Convex ℝ (stdCube k) := by
  intro x hx y hy a b ha hb hab i
  have hxi := hx i
  have hyi := hy i
  constructor
  · have : 0 ≤ a * x i + b * y i :=
      add_nonneg (mul_nonneg ha hxi.1) (mul_nonneg hb hyi.1)
    simpa [Pi.add_apply, Pi.smul_apply] using this
  · have hx' : a * x i ≤ a := by
      simpa using mul_le_mul_of_nonneg_left hxi.2 ha
    have hy' : b * y i ≤ b := by
      simpa using mul_le_mul_of_nonneg_left hyi.2 hb
    have : a * x i + b * y i ≤ 1 := by
      linarith
    simpa [Pi.add_apply, Pi.smul_apply] using this

/-- The whole standard cube is one of its cube faces. -/
@[category test, AMS 52]
theorem stdCube_isCubeFace (k : ℕ) : IsCubeFace k (stdCube k) := by
  refine ⟨fun _ => none, ?_⟩
  ext x
  simp [stdCube]

/-- Every facet is a face. -/
@[category test, AMS 52]
theorem facet_isFace {d : ℕ} {P F : Set (Point d)} (h : IsFacet d P F) : IsFace P F :=
  h.1

/-- An odd natural number is not even. -/
@[category test, AMS 52]
theorem odd_facetCount_not_even {d : ℕ} {P : Set (Point d)} (h : Odd (facetCount d P)) :
    ¬ Even (facetCount d P) :=
  Nat.not_even_iff_odd.2 h

end OddCubicalPolytopes
