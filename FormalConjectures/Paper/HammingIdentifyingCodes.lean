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
# Identifying codes in three-dimensional Hamming graphs

A code identifies a vertex by the codewords at Hamming distance at most one from it.
How small can the code be on six or seven symbols if every identifier must be nonempty
and distinct? The codes are unrestricted.

* P. Gaur, [Improved identifying codes for six- and seven-symbol Hamming graphs](https://github.com/pragyaangaur/discrete-geometry/blob/ba472bf6f318bd4dd0acdc7fc76d9ea590b83c76/finite-geometry/manuscripts/identifying-code-seven/paper.pdf),
  §1, Theorem 1 and the two explicit constructions.
* V. Junnila, T. Laihonen and T. Lehtilä,
  [On a conjecture regarding identification in Hamming graphs](https://doi.org/10.37236/7828).
-/

@[expose] public section

namespace HammingIdentifyingCodes

/-- A vertex of $H(3,q)$ is a word of length three. -/
abbrev Vertex (q : ℕ) := Fin q × Fin q × Fin q

/-- A codeword belongs to the closed neighborhood exactly when at least two
coordinates agree with the vertex. -/
def identifier {q : ℕ} (C : Finset (Vertex q)) (v : Vertex q) : Finset (Vertex q) :=
  C.filter fun w =>
    (v.1 == w.1 && v.2.1 == w.2.1) ||
    (v.1 == w.1 && v.2.2 == w.2.2) ||
    (v.2.1 == w.2.1 && v.2.2 == w.2.2)

/-- The code dominates the graph and separates all pairs of vertices. -/
def IsIdentifying {q : ℕ} (C : Finset (Vertex q)) : Prop :=
  (∀ v, (identifier C v).Nonempty) ∧ Function.Injective (identifier C)

/-- It suffices to count the distinct identifiers after checking domination. -/
@[category API, AMS 5 94]
theorem identifying_of_card_image {q : ℕ} (C : Finset (Vertex q))
    (hdom : ∀ v, (identifier C v).Nonempty)
    (hcard : (Finset.univ.image (identifier C)).card = (Finset.univ : Finset (Vertex q)).card) :
    IsIdentifying C := by
  refine ⟨hdom, fun v w h => ?_⟩
  exact Finset.card_image_iff.mp hcard (Finset.mem_univ v) (Finset.mem_univ w) h

private def code6 : Finset (Vertex 6) :=
  {(0, 0, 4), (0, 1, 0), (0, 2, 1), (0, 3, 1), (0, 3, 5), (0, 4, 3), (1, 0, 5),
   (1, 1, 4), (1, 3, 0), (1, 3, 2), (1, 4, 1), (1, 5, 3), (2, 0, 2), (2, 2, 3),
   (2, 3, 5), (2, 4, 0), (2, 5, 4), (3, 0, 3), (3, 1, 2), (3, 2, 4), (3, 4, 5),
   (3, 5, 0), (4, 0, 1), (4, 0, 3), (4, 1, 1), (4, 2, 5), (4, 4, 5), (4, 5, 1),
   (4, 5, 2), (5, 1, 3), (5, 2, 5), (5, 3, 0), (5, 3, 4), (5, 4, 2)}

set_option maxRecDepth 100000 in
set_option maxHeartbeats 4000000 in
/-- The 34-word construction gives 216 distinct nonempty identifiers. -/
@[category test, AMS 5 94]
theorem witness_6 : ∃ C : Finset (Vertex 6), IsIdentifying C ∧ C.card = 34 := by
  refine ⟨code6, identifying_of_card_image _ ?_ ?_, by decide⟩
  · decide
  · decide

private def code7 : Finset (Vertex 7) :=
  {(0, 0, 6), (0, 1, 3), (0, 2, 1), (0, 3, 5), (0, 4, 4), (0, 5, 0), (1, 0, 5),
   (1, 1, 2), (1, 2, 4), (1, 3, 1), (1, 4, 3), (1, 5, 1), (1, 6, 0), (2, 0, 3),
   (2, 1, 1), (2, 2, 5), (2, 3, 2), (2, 4, 2), (2, 5, 3), (2, 6, 4), (3, 1, 4),
   (3, 2, 6), (3, 3, 0), (3, 4, 6), (3, 5, 5), (3, 6, 3), (4, 0, 1), (4, 1, 0),
   (4, 2, 1), (4, 3, 2), (4, 4, 6), (4, 6, 5), (5, 0, 4), (5, 1, 6), (5, 2, 0),
   (5, 3, 3), (5, 4, 5), (5, 5, 2), (5, 6, 1), (6, 0, 0), (6, 0, 2), (6, 3, 1),
   (6, 5, 3), (6, 5, 4), (6, 5, 5), (6, 6, 2), (6, 6, 6)}

set_option maxRecDepth 100000 in
set_option maxHeartbeats 4000000 in
/-- The 47-word construction gives 343 distinct nonempty identifiers. -/
@[category test, AMS 5 94]
theorem witness_7 : ∃ C : Finset (Vertex 7), IsIdentifying C ∧ C.card = 47 := by
  refine ⟨code7, identifying_of_card_image _ ?_ ?_, by decide⟩
  · decide
  · decide

/-- The minimum size as a function of alphabet size. -/
def identifying_minimum.answer : ℕ → ℕ := by sorry

/-- Determine the minimum cardinality of an identifying code in $H(3,q)$ for
$q \in \{6,7\}$. The constructions above give upper bounds of $34$ and $47$. -/
@[category research open, question value, AMS 5 94]
theorem identifying_minimum (q : ℕ) (hq : q = 6 ∨ q = 7) :
    IsLeast {m : ℕ | ∃ C : Finset (Vertex q), IsIdentifying C ∧ C.card = m}
      (identifying_minimum.answer q) := by
  sorry

end HammingIdentifyingCodes
