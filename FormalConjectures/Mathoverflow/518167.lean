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
# Mathoverflow 518167: Dissecting a cube into a prime number of congruent convex pieces

This file asks whether, for every prime $p \geq 5$, every dissection of a cube into $p$ mutually
congruent convex pieces consists of $p$ parallel slabs. For $p = 3$ the answer is no: three
half-planes bounded by a body diagonal at angles of $120^\circ$ cut the cube into three congruent
pieces.

*References:*
- [mathoverflow/518167](https://mathoverflow.net/questions/518167).
- [mathoverflow/492841](https://mathoverflow.net/questions/492841).
-/

@[expose] public section

namespace Mathoverflow518167

/-- Three-dimensional Euclidean space. -/
abbrev Space := EuclideanSpace ℝ (Fin 3)

/-- The unit cube $[0, 1]^3$. -/
def cube : Set Space := {x | ∀ i, x i ∈ Set.Icc (0 : ℝ) 1}

/-- A rigid motion of space, including reflections. -/
abbrev RigidMotion := AffineIsometryEquiv ℝ Space Space

/-- The sets in $P$ are convex bodies with nonempty interior, contained in the cube, whose union
is the cube and whose interiors are pairwise disjoint. -/
def IsConvexDissection (P : Finset (Set Space)) : Prop :=
  (∀ A ∈ P, Convex ℝ A ∧ IsClosed A ∧ A ⊆ cube ∧ (interior A).Nonempty) ∧
    ⋃ A ∈ P, A = cube ∧
      ∀ A ∈ P, ∀ B ∈ P, A ≠ B → Disjoint (interior A) (interior B)

/-- Any two pieces are congruent by a rigid motion. -/
def MutuallyCongruent (P : Finset (Set Space)) : Prop :=
  ∀ A ∈ P, ∀ B ∈ P, ∃ f : RigidMotion, f '' A = B

/-- The pieces are slabs cut off by planes orthogonal to one common direction $v$. -/
def IsParallelSlabDissection (P : Finset (Set Space)) : Prop :=
  ∃ v : Space, v ≠ 0 ∧ ∀ A ∈ P, ∃ a b : ℝ,
    A = cube ∩ {x | a ≤ inner ℝ v x ∧ inner ℝ v x ≤ b}

/-- For every prime $p \geq 5$, must every dissection of a cube into $p$ mutually congruent convex
pieces be a dissection into parallel slabs? -/
@[category research open, question, AMS 5 52]
theorem mathoverflow_518167 :
    ∀ p : ℕ, p.Prime → 5 ≤ p → ∀ P : Finset (Set Space), P.card = p →
      IsConvexDissection P → MutuallyCongruent P → IsParallelSlabDissection P := by
  sorry

end Mathoverflow518167
