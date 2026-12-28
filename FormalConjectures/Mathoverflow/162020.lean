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
# MathOverflow 162020: domino tilings of regions of given area

*References:*
- [MathOverflow 162020](https://mathoverflow.net/questions/162020)
  **Which region in the plane with a given area has the most domino tilings?**

The question asks whether a $2n \times 2n$ square has the most domino tilings among all regions
with area $4n^2$. A region is read here as a finite set of cells of the square grid (a polyomino,
not necessarily connected). Rick Kenyon reported on the thread that, by his methods, the
conjecture is asymptotically true for dilations of a fixed rectilinear region. For small numbers
of dominoes the maximizers are thin rectangles, but the $4 \times 4$ square (36 tilings) beats the
$2 \times 8$ rectangle (34 tilings).
-/

@[expose] public section

namespace Mathoverflow162020

/-- A cell of the square grid. -/
abbrev Cell := ℤ × ℤ

/-- Two cells are **adjacent** when they share an edge. -/
def Adjacent (c d : Cell) : Prop :=
  (c.1 - d.1).natAbs + (c.2 - d.2).natAbs = 1

/-- A **domino** is a two-element set of adjacent cells. -/
def IsDomino (D : Finset Cell) : Prop :=
  D.card = 2 ∧ ∀ c ∈ D, ∀ d ∈ D, c ≠ d → Adjacent c d

/-- `T` is a **domino tiling** of the region `R` if `T` is a set of dominoes that are pairwise
disjoint and whose union is `R`. -/
def IsDominoTiling (R : Finset Cell) (T : Finset (Finset Cell)) : Prop :=
  (∀ D ∈ T, IsDomino D ∧ D ⊆ R) ∧
  (∀ D₁ ∈ T, ∀ D₂ ∈ T, D₁ ≠ D₂ → Disjoint D₁ D₂) ∧
  T.biUnion id = R

/-- The set of all domino tilings of `R`. It is finite, since every domino of a tiling is a
subset of `R`. -/
def dominoTilings (R : Finset Cell) : Set (Finset (Finset Cell)) :=
  {T | IsDominoTiling R T}

/-- The number of domino tilings of the region `R`. -/
noncomputable def numDominoTilings (R : Finset Cell) : ℕ :=
  (dominoTilings R).ncard

/-- The $2n \times 2n$ square, as the set of cells $\{0, \dots, 2n-1\}^2$. -/
def square (n : ℕ) : Finset Cell :=
  (Finset.range (2 * n) ×ˢ Finset.range (2 * n)).image fun p => ((p.1 : ℤ), (p.2 : ℤ))

/--
Does a $2n \times 2n$ square have the most domino tilings among all regions with area $4n^2$?

For every $n$ and every finite set $R$ of $4n^2$ grid cells, the number of domino tilings of $R$
is at most the number of domino tilings of the $2n \times 2n$ square.
-/
@[category research open, question, AMS 5]
theorem mathoverflow_162020 :
    ∀ n : ℕ, ∀ R : Finset Cell, R.card = 4 * n ^ 2 →
      numDominoTilings R ≤ numDominoTilings (square n) := by
  sorry

end Mathoverflow162020
