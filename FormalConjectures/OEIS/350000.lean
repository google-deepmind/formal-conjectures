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
# Cells of a regular $n$-gon after $k$ generations of mitosis

$a(n,k)$ ($n \ge 3$, $k \ge 0$) is the number of cells in a regular $n$-gon after $k$ generations
of mitosis, where a cell is a bounded face of the planar drawing.

Generation $0$ is the regular $n$-gon with a single cell. At each later stage, every existing cell
is split by drawing the chords between every pair of arrangement vertices on the boundary of that
cell. Vertices and edges are those of the planar drawing itself (points where the drawing is not
locally a single line, and the pieces between them), so a chord drawn along an existing side
changes nothing. The first step is the classical dissection by all diagonals of a regular $n$-gon,
so $a(n,1)$ is [A007678](https://oeis.org/A007678)$(n)$.

*References:*
- [A350000](https://oeis.org/A350000)
-/

@[expose] public section

namespace OeisA350000

/-- The `k`-th vertex of a regular `n`-gon on the unit circle. -/
noncomputable def vertex (n k : ℕ) : ℂ :=
  Complex.exp (2 * Real.pi * Complex.I * (k : ℂ) / n)

/-- The sides of the regular `n`-gon. For the last side, `vertex n n` equals
`vertex n 0`. -/
def gonEdges (n : ℕ) : Set (Set ℂ) :=
  {s | ∃ k : ℕ, k < n ∧ s = segment ℝ (vertex n k) (vertex n (k + 1))}

/-- The union of a set of segments. -/
def arrUnion (segs : Set (Set ℂ)) : Set ℂ :=
  ⋃ s ∈ segs, s

/-- `z` is a regular point of the plane set `U` if, near `z`, `U` is exactly one straight line
through `z`. -/
def IsRegularPoint (U : Set ℂ) (z : ℂ) : Prop :=
  ∃ ε > (0 : ℝ), ∃ v : ℂ, v ≠ 0 ∧
    U ∩ Metric.ball z ε = {w | ∃ t : ℝ, w = z + t • v} ∩ Metric.ball z ε

/-- Arrangement vertices: the points of the drawing that are not regular, i.e. corners, crossings,
T-junctions and segment ends. This depends only on the union of the segments, so overlapping or
repeated collinear segments create no vertices. -/
def arrVertices (segs : Set (Set ℂ)) : Set ℂ :=
  {z | z ∈ arrUnion segs ∧ ¬ IsRegularPoint (arrUnion segs) z}

/-- Bounded cells (faces) of a segment arrangement. -/
def IsCell (segs : Set (Set ℂ)) (R : Set ℂ) : Prop :=
  ∃ z, z ∉ arrUnion segs ∧
    R = connectedComponentIn (arrUnion segs)ᶜ z ∧
    Bornology.IsBounded R

/-- The set of bounded cells. -/
def cells (segs : Set (Set ℂ)) : Set (Set ℂ) :=
  {R | IsCell segs R}

/-- All chords among a set of points. -/
def chordsOf (P : Set ℂ) : Set (Set ℂ) :=
  {s | ∃ p q, p ∈ P ∧ q ∈ P ∧ p ≠ q ∧ s = segment ℝ p q}

/-- One mitosis step: add, in every cell, every chord among the arrangement
vertices on that cell's boundary. -/
def mitosisStep (segs : Set (Set ℂ)) : Set (Set ℂ) :=
  segs ∪ ⋃ R ∈ cells segs, chordsOf (arrVertices segs ∩ frontier R)

/-- The segment arrangement after `k` generations, starting from the regular
`n`-gon. -/
def mitosisSegs (n : ℕ) : ℕ → Set (Set ℂ)
  | 0 => gonEdges n
  | k + 1 => mitosisStep (mitosisSegs n k)

/-- The number of cells of a regular $n$-gon after $k$ generations. -/
noncomputable def a (n k : ℕ) : ℕ :=
  (cells (mitosisSegs n k)).ncard

/-- The triangle is a single cell: $a(3,0) = 1$. -/
@[category test, AMS 5 52]
theorem a_3_0 : a 3 0 = 1 := by
  sorry

/-- The two diagonals split the square into $4$ cells: $a(4,1) = 4$. -/
@[category test, AMS 5 52]
theorem a_4_1 : a 4 1 = 4 := by
  sorry

/-- The diagonals split the pentagon into $11$ cells: $a(5,1) = 11$. -/
@[category test, AMS 5 52]
theorem a_5_1 : a 5 1 = 11 := by
  sorry

/-- $a(6,2) = 42$. -/
@[category test, AMS 5 52]
theorem a_6_2 : a 6 2 = 42 := by
  sorry

/-- $a(7,1) = 50$. -/
@[category test, AMS 5 52]
theorem a_7_1 : a 7 1 = 50 := by
  sorry

/-- The edges of an arrangement: the connected pieces of the drawing between its vertices. Like
`arrVertices`, this depends only on the union of the segments. -/
def IsEdge (segs : Set (Set ℂ)) (e : Set ℂ) : Prop :=
  ∃ z, z ∈ arrUnion segs \ arrVertices segs ∧
    e = connectedComponentIn (arrUnion segs \ arrVertices segs) z

/-- The edges on the boundary of a cell. -/
def sides (segs : Set (Set ℂ)) (R : Set ℂ) : Set (Set ℂ) :=
  {e | IsEdge segs e ∧ e ⊆ frontier R}

/-- A triangular or pentagonal cell. -/
def IsHarmlessCell (segs : Set (Set ℂ)) (R : Set ℂ) : Prop :=
  IsCell segs R ∧ ((sides segs R).encard = 3 ∨ (sides segs R).encard = 5)

/-- The cell containing the origin, present as a shrinking regular $n$-gon when $n$ is odd. -/
def IsCentralCell (segs : Set (Set ℂ)) (R : Set ℂ) : Prop :=
  IsCell segs R ∧ 0 ∈ R

/-- "For a fixed value of n, there are integers r and s, which are small compared to n, such that
T(n,k) is a polynomial in k of degree r for all k >= s." - Conjecture 1 of A350000.

The remark that $r$ and $s$ are small compared to $n$ gives no precise bound, so it is not
formalised. The polynomial has rational coefficients, since an integer-valued polynomial need not
have integer coefficients. -/
@[category research open, AMS 5 52]
theorem eventually_polynomial :
    ∀ n : ℕ, 3 ≤ n →
      ∃ P : Polynomial ℚ, ∃ s : ℕ,
        ∀ k : ℕ, s ≤ k → (a n k : ℚ) = Polynomial.eval (k : ℚ) P := by
  sorry

/-- "Apart from the central n-gon when n is odd, any cell will eventually split into a mixture of
triangles and pentagons." - Conjecture 2 of A350000.

This is read per cell: for every cell `R` after `k₀` generations that is not the central cell, all
cells inside `R` are triangles or pentagons from some generation on. -/
@[category research open, AMS 5 52]
theorem eventually_triangles_or_pentagons :
    ∀ n : ℕ, 3 ≤ n → ∀ k₀ : ℕ, ∀ R : Set ℂ, IsCell (mitosisSegs n k₀) R →
      ¬ (Odd n ∧ IsCentralCell (mitosisSegs n k₀) R) →
      ∃ s : ℕ, ∀ k : ℕ, k₀ + s ≤ k → ∀ R' : Set ℂ,
        IsCell (mitosisSegs n k) R' → R' ⊆ R → IsHarmlessCell (mitosisSegs n k) R' := by
  sorry

end OeisA350000
