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
# The rectilinear crossing number of the complete graph

The *rectilinear crossing number* $\overline{\operatorname{cr}}(G)$ of a graph $G$ is the least
number of crossings in a drawing of $G$ in the plane in which every edge is a straight line
segment.

For the complete graph $K_n$, a straight-line drawing is given by placing the $n$ vertices at
$n$ points of the plane, no three on a line. A quadruple of vertices in convex position determines
a convex quadrilateral whose diagonals form a single crossing pair of edges, so
$\overline{\operatorname{cr}}(K_n)$ is the least number of convex quadrilaterals determined by
$n$ points in the plane, no three on a line.

The values are $0, 0, 0, 0, 1, 3, 9, 19, 36, 62, \dots$ for $n = 1, 2, 3, \dots$
(OEIS A014540). They are known for $n \leq 27$ and $n = 30$, but no general formula is known, and
the problem of determining $\overline{\operatorname{cr}}(K_n)$ is open. The rectilinear crossing
number is closely related to Sylvester's four point problem: the probability that four random
points in a convex region are in convex position.

*References:*
- [Wikipedia: Crossing number (graph theory)](https://en.wikipedia.org/wiki/Crossing_number_(graph_theory))
- [OEIS A014540](https://oeis.org/A014540)
- A. Brodsky, S. Durocher, E. Gethner, *The rectilinear crossing number of $K_{10}$ is 62*,
  Electron. J. Combin. 8 (2001), R23.
- B. M. Ábrego, S. Fernández-Merchant, J. Leaños, G. Salazar, *The maximum number of halving
  lines and the rectilinear crossing number of $K_n$ for $n \leq 27$*, Electron. Notes Discrete
  Math. 30 (2008), 261–266.
- Symmetric configurations and exact values up to $n = 30$,
  [doi:10.57717/cgt.v5i2.75](https://doi.org/10.57717/cgt.v5i2.75) (2026).
-/

@[expose] public section

open EuclideanGeometry

namespace RectilinearCrossingNumber

/-- The number of convex quadrilaterals determined by a finite point set `P`: the number of
four-element subsets of `P` that are in convex position. -/
noncomputable def convexQuadCount (P : Finset ℝ²) : ℕ :=
  Set.ncard {S : Finset ℝ² | S ⊆ P ∧ S.card = 4 ∧ ConvexIndep (S : Set ℝ²)}

/-- The set of numbers of convex quadrilaterals determined by sets of `n` points in the plane with
no three on a line. -/
def crossingCounts (n : ℕ) : Set ℕ :=
  {m | ∃ P : Finset ℝ², P.card = n ∧ NonTrilinear (P : Set ℝ²) ∧ convexQuadCount P = m}

/-- The rectilinear crossing number $\overline{\operatorname{cr}}(K_n)$ of the complete graph on
`n` vertices: the least number of convex quadrilaterals determined by `n` points in the plane, no
three on a line. -/
noncomputable def rectilinearCrossingNumber (n : ℕ) : ℕ := sInf (crossingCounts n)

/-- The answer to the rectilinear crossing number problem for complete graphs. -/
def rectilinear_crossing_number.answer : ℕ → ℕ := sorry

/--
**The rectilinear crossing number of the complete graph.**

What is the rectilinear crossing number $\overline{\operatorname{cr}}(K_n)$ of the complete graph
on $n$ vertices, that is, the least number of crossings in a drawing of $K_n$ in which all edges
are straight line segments? Equivalently, what is the least number of convex quadrilaterals
determined by a set of $n$ points in the plane, no three on a line?
-/
@[category research open, question value, AMS 5 52]
theorem rectilinear_crossing_number (n : ℕ) :
    rectilinearCrossingNumber n = rectilinear_crossing_number.answer n := by
  sorry

/-- Any set of fewer than four points determines no convex quadrilaterals. -/
@[category test, AMS 52]
theorem convexQuadCount_eq_zero_of_card_lt_four {P : Finset ℝ²} (hP : P.card < 4) :
    convexQuadCount P = 0 := by
  have hempty : {S : Finset ℝ² | S ⊆ P ∧ S.card = 4 ∧ ConvexIndep (S : Set ℝ²)} = ∅ := by
    ext S
    simp only [Set.mem_ofPred_eq, Set.mem_empty_iff_false, iff_false]
    rintro ⟨hsub, hcard, -⟩
    have := Finset.card_le_card hsub
    omega
  simp [convexQuadCount, hempty]

/-- The rectilinear crossing number of $K_0$ is $0$. -/
@[category test, AMS 52]
theorem rectilinearCrossingNumber_zero : rectilinearCrossingNumber 0 = 0 := by
  apply Nat.eq_zero_of_le_zero
  apply Nat.sInf_le
  refine ⟨∅, rfl, ?_, convexQuadCount_eq_zero_of_card_lt_four (by decide)⟩
  intro x hx; simp at hx

end RectilinearCrossingNumber
