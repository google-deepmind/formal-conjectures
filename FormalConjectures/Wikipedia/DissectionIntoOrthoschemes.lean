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
# Hadwiger's conjecture on dissection into orthoschemes

An *orthoscheme* (or path simplex) in $d$-dimensional space is a simplex whose vertices can be
ordered $v_0, v_1, \dots, v_d$ so that the successive edge vectors $v_1 - v_0, \dots, v_d - v_{d-1}$
are pairwise orthogonal. In the plane an orthoscheme is a right triangle.

Hadwiger (1956) conjectured that there is a function $f$ such that every $d$-dimensional simplex
can be dissected into at most $f(d)$ orthoschemes. A dissection is a representation of the simplex
as a union of orthoschemes with pairwise disjoint interiors.

The conjecture is known in small dimensions: every triangle splits into at most $2$ right
triangles, every tetrahedron into at most $12$ orthoschemes (Lenhard 1960; optimal by Böhm 1980),
and dimensions $4$ and $5$ have finite bounds. It is open for all $d > 5$.

Points of $d$-space are `EuclideanSpace ℝ (Fin d)`. A dissection is allowed to use orthoschemes
of lower dimension (degenerate ones), which does not change the problem.

*References:*
- [Wikipedia: Dissection into orthoschemes](https://en.wikipedia.org/wiki/Dissection_into_orthoschemes)
- [Wikipedia: List of unsolved problems in mathematics](https://en.wikipedia.org/wiki/List_of_unsolved_problems_in_mathematics)
- [Le60] H.-C. Lenhard, *Zerlegung von Tetraedern in Orthogonaltetraeder*, Elem. Math. 15 (1960).
- [Bö80] J. Böhm, *Zur vollständigen Zerlegung der euklidischen und nichteuklidischen Tetraeder in
  Orthogonal-Tetraeder*, Beiträge Algebra Geom. 9 (1980), 29–54.
-/

@[expose] public section

namespace DissectionIntoOrthoschemes

open scoped RealInnerProductSpace

/-- Euclidean $d$-space. -/
abbrev Space (d : ℕ) := EuclideanSpace ℝ (Fin d)

/-- A $d$-dimensional **simplex** is the convex hull of $d + 1$ affinely independent points. -/
@[category API, AMS 52]
def IsSimplex (d : ℕ) (S : Set (Space d)) : Prop :=
  ∃ p : Fin (d + 1) → Space d, AffineIndependent ℝ p ∧ S = convexHull ℝ (Set.range p)

/-- An **orthoscheme** in $d$-space is the convex hull of points $v_0, \dots, v_d$ such that the
successive edge vectors $v_{i+1} - v_i$ are pairwise orthogonal. -/
@[category API, AMS 52]
def IsOrthoscheme (d : ℕ) (T : Set (Space d)) : Prop :=
  ∃ v : Fin (d + 1) → Space d, T = convexHull ℝ (Set.range v) ∧
    ∀ i j : Fin d, i ≠ j → inner ℝ (v i.succ - v i.castSucc) (v j.succ - v j.castSucc) = 0

/-- A finite family $P$ of orthoschemes **dissects** $S$ if the members of $P$ cover $S$ and have
pairwise disjoint interiors. -/
@[category API, AMS 52]
def IsDissection (d : ℕ) (S : Set (Space d)) (P : Finset (Set (Space d))) : Prop :=
  (∀ T ∈ P, IsOrthoscheme d T) ∧ ⋃ T ∈ P, T = S ∧
    (P : Set (Set (Space d))).Pairwise fun T U ↦ Disjoint (interior T) (interior U)

/-- The point $(x, y)$ of the plane. -/
@[category API, AMS 52]
noncomputable def pt (x y : ℝ) : Space 2 := !₂[x, y]

/-- The right triangle with vertices $(0,0)$, $(1,0)$, $(0,1)$. -/
@[category API, AMS 52]
noncomputable def rightTriangle : Set (Space 2) := convexHull ℝ {pt 0 0, pt 1 0, pt 0 1}

/-- The right triangle is an orthoscheme, via the ordering $(1,0), (0,0), (0,1)$. -/
@[category test, AMS 52]
theorem rightTriangle_isOrthoscheme : IsOrthoscheme 2 rightTriangle := by
  refine ⟨![pt 1 0, pt 0 0, pt 0 1], ?_, ?_⟩
  · simp only [rightTriangle, Matrix.range_cons, Matrix.range_empty, Set.union_empty]
    congr 1
    ext x
    simp only [Set.mem_insert_iff, Set.mem_singleton_iff, Set.mem_union]
    tauto
  · intro i j hij
    fin_cases i <;> fin_cases j <;> simp_all [pt, PiLp.inner_apply, Fin.sum_univ_two]


/-- A single orthoscheme is a dissection of itself. -/
@[category test, AMS 52]
theorem isDissection_singleton_rightTriangle : IsDissection 2 rightTriangle {rightTriangle} := by
  refine ⟨fun T hT ↦ by rw [Finset.mem_singleton.1 hT]; exact rightTriangle_isOrthoscheme, ?_, ?_⟩
  · simp
  · intro T hT U hU hTU
    rw [Finset.coe_singleton, Set.mem_singleton_iff] at hT hU
    exact absurd (hT.trans hU.symm) hTU

/--
**Hadwiger's conjecture on dissection into orthoschemes** (1956). There is a function $f$ such
that every $d$-dimensional simplex can be dissected into at most $f(d)$ orthoschemes. This is
known for $d \le 5$ and open for every $d > 5$.
-/
@[category research open, AMS 52]
theorem hadwiger_dissection_into_orthoschemes :
    ∃ f : ℕ → ℕ, ∀ (d : ℕ) (S : Set (Space d)), IsSimplex d S →
      ∃ P : Finset (Set (Space d)), IsDissection d S P ∧ P.card ≤ f d := by
  sorry

end DissectionIntoOrthoschemes
