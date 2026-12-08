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
# $k$-gons formed by compass circles on the vertices of a regular $n$-gon

$T(n,k)$ ($n \ge 2$, $k \ge 2$) is the number of $k$-gons among all circles that can be drawn
on the vertices of a regular $n$-gon with a compass. As in A331702, each ordered pair of distinct
vertices gives the circle centred at the first vertex through the second.

A $k$-gon is a bounded connected component of the complement of the union of the circles whose
frontier contains exactly $k$ edges. The vertices of the arrangement are the points on at least
two distinct circles, and the edges are the connected components of a circle minus these
vertices. Only bounded regions are counted, as in A359046.

*References:*
- [A359061](https://oeis.org/A359061)
- [A331702](https://oeis.org/A331702)
- [A359046](https://oeis.org/A359046)
-/

@[expose] public section

namespace OeisA359061

/-- The `k`-th vertex of a regular `n`-gon on the unit circle. -/
noncomputable def vertex (n k : ℕ) : ℂ :=
  Complex.exp (2 * Real.pi * Complex.I * k / n)

/-- The vertex set of a regular `n`-gon. -/
def vertices (n : ℕ) : Set ℂ :=
  {z | ∃ k < n, z = vertex n k}

/-- The circles centred at one vertex and passing through another vertex. -/
def circles (n : ℕ) : Set (Set ℂ) :=
  {C | ∃ c ∈ vertices n, ∃ p ∈ vertices n, c ≠ p ∧ C = Metric.sphere c (dist c p)}

/-- The union of all circles. -/
def figure (n : ℕ) : Set ℂ :=
  ⋃ C ∈ circles n, C

/-- The vertices of the arrangement: the points on at least two distinct circles. -/
def arrVertices (n : ℕ) : Set ℂ :=
  {z | ∃ C₁ ∈ circles n, ∃ C₂ ∈ circles n, C₁ ≠ C₂ ∧ z ∈ C₁ ∧ z ∈ C₂}

/-- An edge of the arrangement: a connected component of a circle minus the vertices of the
arrangement. -/
def IsEdge (n : ℕ) (e : Set ℂ) : Prop :=
  ∃ C ∈ circles n, ∃ z ∈ C \ arrVertices n, e = connectedComponentIn (C \ arrVertices n) z

/-- A region of the arrangement: a connected component of the complement of the figure. -/
def IsRegion (n : ℕ) (R : Set ℂ) : Prop :=
  ∃ z ∉ figure n, R = connectedComponentIn (figure n)ᶜ z

/-- The edges on the frontier of a region. -/
def sides (n : ℕ) (R : Set ℂ) : Set (Set ℂ) :=
  {e | IsEdge n e ∧ e ⊆ frontier R}

/-- `R` is a bounded region with exactly `k` edges. -/
def IsBoundedKGon (n k : ℕ) (R : Set ℂ) : Prop :=
  IsRegion n R ∧ Bornology.IsBounded R ∧ (sides n R).encard = k

/--
"Conjecture: the only value for $n$ which leads to the creation of $2$-gons is $n = 2$."
-/
@[category research open, AMS 5 51]
theorem conjecture (n : ℕ) (hn : 2 ≤ n) : (∃ R, IsBoundedKGon n 2 R) ↔ n = 2 := by
  sorry

end OeisA359061
