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
# The cubical generalized lower bound conjecture

The long cubical $h$-vector is conjectured to be nondecreasing through its middle
entry. The inequality for the second cubical $g$-number is Jockusch's edge bound.

*References:*
* R. Adin, D. Kalmanovich and E. Nevo, [On the cone of $f$-vectors of cubical
  polytopes](https://arxiv.org/abs/1801.00163), §§2.2 and 7.2.
* E. Babson, L. Billera and C. Chan, *Neighborly cubical spheres and a cubical
  lower bound conjecture*, Israel J. Math. 102 (1997), 297–315.
* W. Jockusch, [The lower and upper bound problems for cubical
  polytopes](https://doi.org/10.1007/BF02189315).
-/

@[expose] public section

namespace CubicalLowerBound

open Polynomial

/-- The poset of nonempty exposed faces, ordered by inclusion. -/
abbrev Faces {d : ℕ} (P : Set (Fin d → ℝ)) :=
  {F : Set (Fin d → ℝ) // IsExposed ℝ P F ∧ F.Nonempty}

/-- A full-dimensional polytope is cubical if each facet has the face poset of a cube. -/
def IsCubicalPolytope {d : ℕ} (P : Set (Fin d → ℝ)) : Prop :=
  (∃ V : Finset (Fin d → ℝ), V.Nonempty ∧ P = convexHull ℝ (V : Set (Fin d → ℝ))) ∧
  affineSpan ℝ P = ⊤ ∧
  ∀ F : Faces P, Module.finrank ℝ (vectorSpan ℝ F.val) + 1 = d →
    Nonempty (Faces F.val ≃o Faces (Set.Icc (0 : Fin (d - 1) → ℝ) 1))

/-- Number of nonempty faces of affine dimension $j$. -/
noncomputable def faceNumber {d : ℕ} (P : Set (Fin d → ℝ)) (j : ℕ) : ℕ :=
  Nat.card {F : Faces P // Module.finrank ℝ (vectorSpan ℝ F.val) = j}

/-- The short cubical $h$-polynomial of the boundary. -/
noncomputable def shortH {d : ℕ} (P : Set (Fin d → ℝ)) : Polynomial ℤ :=
  ∑ j ∈ Finset.range d, C (faceNumber P j : ℤ) * (2 * X) ^ j * (1 - X) ^ (d - 1 - j)

/-- Adin's long cubical $h$-numbers, recovered from the short ones by consecutive sums. -/
noncomputable def longH {d : ℕ} (P : Set (Fin d → ℝ)) : ℕ → ℤ
  | 0 => 2 ^ (d - 1)
  | i + 1 => (shortH P).coeff i - longH P i

/-- For a cubical $d$-polytope, the long cubical $h$-numbers are nondecreasing
up to index $\lfloor d/2\rfloor$. -/
@[category research open, AMS 5 52]
theorem cubical_generalized_lower_bound (d : ℕ) (hd : 3 ≤ d)
    (P : Set (Fin d → ℝ)) (hP : IsCubicalPolytope P) (i : ℕ)
    (hi : 1 ≤ i) (him : 2 * i ≤ d) : longH P (i - 1) ≤ longH P i := by
  sorry

/-- Jockusch's edge bound is the second cubical $g$-inequality in dimensions at least
four. The displayed edge inequality also holds in dimension three. -/
@[category research solved, AMS 5 52, formal_proof using lean4 at
  "https://palomar-registry.org/entry.html?id=PALOMAR-2026-12-06-000027"]
theorem cubical_generalized_lower_bound.variants.edges (d : ℕ) (hd : 3 ≤ d)
    (P : Set (Fin d → ℝ)) (hP : IsCubicalPolytope P) :
    (d + 1) * faceNumber P 0 ≤ 2 * faceNumber P 1 + 2 ^ d := by
  sorry

end CubicalLowerBound
