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
# The map folding enumeration problem

A rectangular *map* is a sheet of paper divided into an $h \\times w$ grid of cells by horizontal
and vertical creases. Folding the map flat along all of its creases stacks the cells into a single
pile. The *map folding enumeration problem* asks how many distinct flat foldings an
$h \\times w$ map has, where two foldings are distinct when they give different orders of the
labeled cells in the pile.

A folding is encoded by the order of the cells in the stack. Draw each crease segment (hinge)
between two neighbouring cells as an arc joining the positions of the two cells in the stack.
Horizontal hinges lie on one of two sides of the folded pile according to the parity of their
column, and vertical hinges lie on one of two further sides according to the parity of their row.
The order is a flat folding exactly when no two arcs on the same side have alternating endpoints.

For a single row this is the stamp folding problem (OEIS A000136). For square maps the numbers are
$1, 8, 1368, 300608, \\dots$ (OEIS A001418). No simple closed formula is known, and it is open
whether the number of foldings of an $n \\times n$ map can be computed in time polynomial in $n$.

*References:*
- [Wikipedia: Map folding](https://en.wikipedia.org/wiki/Map_folding)
- [MathWorld: Map Folding](https://mathworld.wolfram.com/MapFolding.html)
- [OEIS A001418](https://oeis.org/A001418)
- W. F. Lunnon, *Multi-dimensional map-folding*, Comput. J. 14 (1971), 75–80.
- D. J. Smith, *Counting Foldings of a Square Map in Subexponential Time* (2026),
  https://github.com/zamadatix/square-map-foldings
- Issue https://github.com/google-deepmind/formal-conjectures/issues/2278
-/

@[expose] public section

namespace MapFolding

/-- A cell of an `h × w` grid, given by its row and column. -/
abbrev Cell (h w : ℕ) := Fin h × Fin w

/-- Two intervals $[\\min(a,b), \\max(a,b)]$ and $[\\min(c,d), \\max(c,d)]$ *alternate* when their
endpoints interleave: `a < c < b < d` or `c < a < d < b` after ordering each pair. -/
def Alternates (a b c d : ℕ) : Prop :=
  (min a b < min c d ∧ min c d < max a b ∧ max a b < max c d) ∨
  (min c d < min a b ∧ min a b < max c d ∧ max c d < max a b)

instance (a b c d : ℕ) : Decidable (Alternates a b c d) := by
  unfold Alternates; infer_instance

/-- A *hinge* of the grid: a pair of cells sharing an edge, together with the side of the folded
pile on which the crease lies. The side is `false` for a horizontal hinge and `true` for a
vertical hinge, paired with the parity of the column (resp. row) of the first cell. -/
abbrev Hinge (h w : ℕ) := Cell h w × Cell h w × Bool × Bool

/-- The hinges of the `h × w` grid. -/
def hinges (h w : ℕ) : Finset (Hinge h w) :=
  (Finset.univ.filter fun e : Cell h w × Cell h w =>
      e.1.1 = e.2.1 ∧ e.1.2.val + 1 = e.2.2.val).image
      (fun e => (e.1, e.2, false, decide (e.1.2.val % 2 = 1))) ∪
  (Finset.univ.filter fun e : Cell h w × Cell h w =>
      e.1.2 = e.2.2 ∧ e.1.1.val + 1 = e.2.1.val).image
      (fun e => (e.1, e.2, true, decide (e.1.1.val % 2 = 1)))

/-- A stack order `ρ` of the cells is a *flat folding* of the `h × w` map if no two hinges on the
same side of the pile give alternating arcs. -/
def IsMapFolding {h w : ℕ} (ρ : Cell h w ≃ Fin (h * w)) : Prop :=
  ∀ e ∈ hinges h w, ∀ f ∈ hinges h w, e.2.2 = f.2.2 →
    ¬ Alternates (ρ e.1).val (ρ e.2.1).val (ρ f.1).val (ρ f.2.1).val

instance {h w : ℕ} (ρ : Cell h w ≃ Fin (h * w)) : Decidable (IsMapFolding ρ) := by
  unfold IsMapFolding; infer_instance

/-- The answer to the map folding enumeration problem. -/
def map_folding_count.answer : ℕ → ℕ → ℕ := sorry

/-- The number of flat foldings of an `h × w` map with labeled cells. -/
def mapFoldings (h w : ℕ) : ℕ :=
  (Finset.univ.filter fun ρ : Cell h w ≃ Fin (h * w) => IsMapFolding ρ).card

/--
**The map folding enumeration problem.** How many flat foldings does an $h \\times w$ map have?
-/
@[category research open, question value, AMS 5]
theorem map_folding_count (h w : ℕ) : mapFoldings h w = map_folding_count.answer h w := by
  sorry

/--
**Complexity of counting square map foldings.** Can the number of flat foldings of an
$n \\times n$ map be computed in time polynomial in $n$?

The input $n$ is given in unary, as a bitstring of length $n$. A subexponential algorithm is known,
and the count reduces to a single #3SAT instance, but no polynomial-time algorithm is known.
-/
@[category research open, question, AMS 5 68]
theorem square_map_folding_count_poly_time :
    ComplexityTheory.IsPolyTime (fun l : List Bool => mapFoldings l.length l.length) := by
  sorry


/-- A $1 \times 1$ map has one folding. -/
@[category test, AMS 5]
theorem mapFoldings_one_one : mapFoldings 1 1 = 1 := by decide +kernel

/-- A $2 \times 2$ map has $8$ foldings. The foldings of the sheet labeled $1, 2, 3, 4$ in reading
order are $1243, 1342, 2134, 2431, 3124, 3421, 4213, 4312$. -/
@[category test, AMS 5]
theorem mapFoldings_two_two : mapFoldings 2 2 = 8 := by decide +kernel

/-- The $8$ foldings of the $2 \times 2$ map, read as sequences of cell labels in reading order,
are exactly those listed in OEIS A001418. -/
@[category test, AMS 5]
theorem mapFoldings_two_two_list :
    ((Finset.univ.filter fun ρ : Cell 2 2 ≃ Fin (2 * 2) => IsMapFolding ρ).image fun ρ =>
      (List.finRange 4).map fun k => let c := ρ.symm k; 2 * c.1.val + c.2.val + 1) =
    {[1, 2, 4, 3], [1, 3, 4, 2], [2, 1, 3, 4], [2, 4, 3, 1],
     [3, 1, 2, 4], [3, 4, 2, 1], [4, 2, 1, 3], [4, 3, 1, 2]} := by
  decide +kernel

/-- A strip of $4$ stamps has $16$ foldings (OEIS A000136). -/
@[category test, AMS 5]
theorem mapFoldings_one_four : mapFoldings 1 4 = 16 := by decide +kernel

/-- A $2 \times 3$ map has $60$ foldings. -/
@[category test, AMS 5]
theorem mapFoldings_two_three : mapFoldings 2 3 = 60 := by decide +kernel

end MapFolding
