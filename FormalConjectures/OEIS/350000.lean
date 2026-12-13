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
# A350000: cells of a regular n-gon after k generations of mitosis.

T(n,k) (n >= 3, k >= 0) is the number of cells in a regular n-gon after k
generations of mitosis, in the sense of planar graph theory (bounded faces).

Generation 0 is the regular n-gon with a single cell. At each later stage,
every existing cell is split by drawing the chords between every pair of
arrangement vertices on the boundary of that cell. The first step is the
classical dissection by all diagonals of a regular n-gon, so T(n,1) = A007678(n).

Conjecture 1: for each fixed n, T(n,k) agrees for all sufficiently large k
with a polynomial in k. (The source also remarks that the degree and the
eventual threshold are small compared to n, without giving a precise bound;
that size remark is recorded here but not formalised.)

Conjecture 2: except for the central regular n-gon that persists when n is odd,
every cell is eventually a triangle or a pentagon.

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

/-- Arrangement vertices: points that lie on at least two distinct segments. -/
def arrVertices (segs : Set (Set ℂ)) : Set ℂ :=
  {z | ∃ s₁ s₂, s₁ ∈ segs ∧ s₂ ∈ segs ∧ s₁ ≠ s₂ ∧ z ∈ s₁ ∧ z ∈ s₂}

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
noncomputable def mitosisSegs (n : ℕ) : ℕ → Set (Set ℂ)
  | 0 => gonEdges n
  | k + 1 => mitosisStep (mitosisSegs n k)

/-- T(n,k): the number of cells after `k` generations. -/
noncomputable def T (n k : ℕ) : ℕ :=
  (cells (mitosisSegs n k)).ncard

/-- The edges of a cell in a given arrangement. -/
def IsEdge (segs : Set (Set ℂ)) (e : Set ℂ) : Prop :=
  ∃ s, s ∈ segs ∧ ∃ z, z ∈ s \ arrVertices segs ∧
    e = connectedComponentIn (s \ arrVertices segs) z

def sides (segs : Set (Set ℂ)) (R : Set ℂ) : Set (Set ℂ) :=
  {e | IsEdge segs e ∧ e ⊆ frontier R}

/-- A triangular or pentagonal cell. -/
def IsHarmlessCell (segs : Set (Set ℂ)) (R : Set ℂ) : Prop :=
  IsCell segs R ∧ ((sides segs R).encard = 3 ∨ (sides segs R).encard = 5)

/-- The cell containing the origin, present as a shrinking regular n-gon when
`n` is odd. -/
def IsCentralCell (segs : Set (Set ℂ)) (R : Set ℂ) : Prop :=
  IsCell segs R ∧ 0 ∈ R

/-- Conjecture 1 of A350000: for each fixed $n \ge 3$, $T(n,k)$ agrees with a polynomial in $k$
for all sufficiently large $k$. -/
@[category research open, AMS 5 52]
theorem eventually_polynomial :
    ∀ n : ℕ, 3 ≤ n →
      ∃ P : Polynomial ℤ, ∃ s : ℕ,
        ∀ k : ℕ, s ≤ k → (T n k : ℤ) = Polynomial.eval (k : ℤ) P := by
  sorry

/-- Conjecture 2 of A350000: apart from the central regular $n$-gon that persists when $n$ is odd,
every cell is eventually a triangle or a pentagon. -/
@[category research open, AMS 5 52]
theorem eventually_triangles_or_pentagons :
    ∀ n : ℕ, 3 ≤ n → ∃ s : ℕ, ∀ k : ℕ, s ≤ k → ∀ R : Set ℂ,
      IsCell (mitosisSegs n k) R →
        IsHarmlessCell (mitosisSegs n k) R ∨
          (Odd n ∧ IsCentralCell (mitosisSegs n k) R) := by
  sorry

end OeisA350000
