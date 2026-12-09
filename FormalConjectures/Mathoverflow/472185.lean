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
# Convex polyhedra cut into two congruent pieces

*References:*
- [mathoverflow/472185](https://mathoverflow.net/questions/472185)
  asked by user [*Nandakumar R*](https://mathoverflow.net/users/142600/nandakumar-r)
- [mathoverflow/370302](https://mathoverflow.net/questions/370302), the planar version, where
  Noam Elkies' pentagon can be cut into two congruent non-convex polygons but not into two
  congruent convex ones.

Conventions:
* A convex polyhedral solid is the convex hull of a finite set with nonempty interior. A
  polyhedral solid is a nonempty finite union of such convex polytopes. A convex solid is a convex
  set with nonempty interior.
* A cut of $P$ into $A$ and $B$ means $P = A \cup B$ with disjoint interiors. As in the title of
  the question, the non-convex pieces are required to be connected (a finite union of convex
  polytopes can be disconnected); convex pieces are connected automatically.
* $A$ and $B$ are congruent when $B$ is the image of $A$ under an isometry of space (reflections
  allowed).
* If $P$ has no cut into two congruent convex pieces, then the pieces of every cut into two
  congruent polyhedral pieces are non-convex, so non-convexity need not be stated.
-/

@[expose] public section

namespace Mathoverflow472185

/-- Three-dimensional Euclidean space. -/
abbrev Space := EuclideanSpace ℝ (Fin 3)

/-- A convex polyhedral solid: the convex hull of a finite set, with nonempty interior. -/
def IsConvexPolytope (P : Set Space) : Prop :=
  ∃ S : Finset Space, P = convexHull ℝ (S : Set Space) ∧ (interior P).Nonempty

/-- A polyhedral solid: a nonempty finite union of convex polyhedral solids. -/
def IsPolyhedralSolid (A : Set Space) : Prop :=
  ∃ F : Finset (Finset Space), F.Nonempty ∧ A = ⋃ S ∈ F, convexHull ℝ (S : Set Space) ∧
    ∀ S ∈ F, (interior (convexHull ℝ (S : Set Space))).Nonempty

/-- `A` and `B` are congruent: `B` is the image of `A` under an isometry. -/
def Congruent (A B : Set Space) : Prop := ∃ φ : Space ≃ᵢ Space, φ '' A = B

/-- `P` is cut into the pieces `A` and `B`. -/
def IsCut (P A B : Set Space) : Prop := P = A ∪ B ∧ Disjoint (interior A) (interior B)

/-- Every set is congruent to itself. -/
@[category test, AMS 52]
theorem congruent_refl (A : Set Space) : Congruent A A :=
  ⟨IsometryEquiv.refl Space, Set.image_id A⟩

/-- A convex polytope is a polyhedral solid. -/
@[category test, AMS 52]
theorem IsConvexPolytope.isPolyhedralSolid {P : Set Space} (h : IsConvexPolytope P) :
    IsPolyhedralSolid P := by
  obtain ⟨S, rfl, hS⟩ := h
  exact ⟨{S}, Finset.singleton_nonempty S, by simp, by simpa using hS⟩

/--
Is there a three-dimensional convex polyhedral solid that can be cut into two mutually congruent
connected (non-convex) polyhedral solids but not into two mutually congruent convex solids?
-/
@[category research open, question, AMS 52]
theorem exists_convexPolytope_congruent_cut :
    ∃ P : Set Space, IsConvexPolytope P ∧
      (∃ A B : Set Space, IsPolyhedralSolid A ∧ IsPolyhedralSolid B ∧ IsConnected A ∧
        IsConnected B ∧ IsCut P A B ∧ Congruent A B) ∧
      ¬ (∃ A B : Set Space, Convex ℝ A ∧ Convex ℝ B ∧ (interior A).Nonempty ∧
        (interior B).Nonempty ∧ IsCut P A B ∧ Congruent A B) := by
  sorry

end Mathoverflow472185
