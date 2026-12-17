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
# The smallest nonrational four-polytope

Firsching asks for the least number of vertices of a four-polytope whose face lattice
has no rational realization. The known interval is $11$ to $15$. The lower bound
uses rational realizability through ten vertices. With eleven vertices rationality is
also known in the presence of a simple vertex.

*References:*
* M. Firsching, [The complete enumeration of 4-polytopes and 3-spheres with
  nine vertices](https://arxiv.org/abs/1803.05205), Question 4.
* C. Folkerts, [Small nonrational
  four-polytopes](https://caiusfolkerts.com/research/papers/nonrational-four-polytopes/),
  Theorem 2 and Corollary 4. See also the [Lean statements of both results](https://github.com/caiusdfolkerts/research/blob/01f80411c2142b5de06bdc9140a626461b545292/small_nonrational/source/papers/small_nonrational.lean#L46).
* C. Folkerts, [A nonrational four-polytope with fifteen
  vertices](https://github.com/caiusdfolkerts/nonrational-four-polytope),
  Theorem 1.1.
-/

@[expose] public section

namespace NonrationalFourPolytopes

/-- Vertex sets of full-dimensional four-polytopes. Requiring the extreme points to be
exactly the listed points makes the vertex count independent of the chosen generators. -/
def IsVertexSet (V : Finset (Fin 4 → ℝ)) : Prop :=
  let P := convexHull ℝ (V : Set (Fin 4 → ℝ))
  affineSpan ℝ P = ⊤ ∧ P.extremePoints ℝ = (V : Set (Fin 4 → ℝ))

/-- The nonempty face poset of the hull of $V$, including its greatest face. -/
abbrev Faces (V : Finset (Fin 4 → ℝ)) :=
  {F : Set (Fin 4 → ℝ) // IsExposed ℝ (convexHull ℝ (V : Set (Fin 4 → ℝ))) F ∧ F.Nonempty}

/-- Vertex counts for which some combinatorial type has no rational realization. -/
def vertexCounts : Set ℕ :=
  {n | ∃ V : Finset (Fin 4 → ℝ), IsVertexSet V ∧ V.card = n ∧
    ¬ ∃ W : Finset (Fin 4 → ℝ), IsVertexSet W ∧
      (∀ w ∈ W, ∀ i, ∃ q : ℚ, (q : ℝ) = w i) ∧ Nonempty (Faces V ≃o Faces W)}

def firsching_four.answer : ℕ := sorry

/-- What is the smallest number of vertices of a nonrational four-polytope? -/
@[category research open, question value, AMS 52]
theorem firsching_four : IsLeast vertexCounts firsching_four.answer := by
  sorry

/-- Can the lower bound be raised from $11$ to $12$? -/
@[category research open, question, AMS 52]
theorem firsching_four.variants.lower : 11 ∉ vertexCounts := by
  sorry

/-- Can the upper bound be reduced from $15$ to $14$ or fewer? -/
@[category research open, question, AMS 52]
theorem firsching_four.variants.upper : ∃ n ≤ 14, n ∈ vertexCounts := by
  sorry

/-- There is a combinatorial type of four-polytope with exactly fifteen vertices
and no rational realization. -/
@[category research solved, AMS 52, formal_proof using lean4 at
  "https://palomar-registry.org/entry.html?id=PALOMAR-2026-11-26-000039"]
theorem firsching_four.variants.fifteen : 15 ∈ vertexCounts := by
  sorry

end NonrationalFourPolytopes
