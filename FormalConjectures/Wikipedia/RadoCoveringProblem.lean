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
# The covering problem of Rado

Tibor Radó observed in 1928 that from any covering of an interval by subintervals one can select
pairwise disjoint intervals whose total length is at least half the length of the covered
interval, and asked for the analogous statement in the plane.

Consider finitely many axis-parallel squares in the plane whose union has area $1$. Let
$m$ be the largest total area of a subcollection of pairwise disjoint squares. **The covering
problem of Rado** asks for the infimum of $m$ over all such families.

Radó proved that the infimum is at least $1/9$ and conjectured that it is $1/4$. For squares of
equal size the value $1/4$ is indeed attained, but in 1973 Ajtai constructed squares of two
sizes for which every pairwise disjoint subcollection has total area at most
$1/4 - 1/1728$. The exact value of the infimum is unknown.

*References:*
- [Wikipedia: Covering problem of Rado](https://en.wikipedia.org/wiki/Covering_problem_of_Rado)
- [Wikipedia: List of unsolved problems in mathematics](https://en.wikipedia.org/wiki/List_of_unsolved_problems_in_mathematics)
- [BDJ10] S. Bereg, A. Dumitrescu and M. Jiang, *On covering problems of Rado*, Algorithmica 57
  (2010), 538–561.
-/

@[expose] public section

open MeasureTheory

namespace RadoCoveringProblem

/-- An axis-parallel square in the plane, given by its lower-left corner `(x, y)` and its side
length `side > 0`. -/
@[category API, AMS 52]
structure Square where
  /-- The $x$-coordinate of the lower-left corner. -/
  x : ℝ
  /-- The $y$-coordinate of the lower-left corner. -/
  y : ℝ
  /-- The side length. -/
  side : ℝ
  side_pos : 0 < side

/-- The set of points of a square, as a closed square. -/
@[category API, AMS 52]
def Square.toSet (S : Square) : Set (ℝ × ℝ) :=
  Set.Icc S.x (S.x + S.side) ×ˢ Set.Icc S.y (S.y + S.side)

/-- The area of a square. -/
@[category API, AMS 52]
def Square.area (S : Square) : ℝ := S.side ^ 2

/-- Two squares are interior-disjoint if their intersection has area zero (they may touch along
their boundaries). -/
@[category API, AMS 52]
def Square.InteriorDisjoint (S T : Square) : Prop :=
  volume (S.toSet ∩ T.toSet) = 0

/-- The area of the union of a finite family of squares. -/
@[category API, AMS 52]
noncomputable def unionArea {ι : Type} (F : Finset ι) (S : ι → Square) : ENNReal :=
  volume (⋃ i ∈ F, (S i).toSet)

/-- The largest total area of a subfamily of pairwise interior-disjoint squares. -/
@[category API, AMS 52]
noncomputable def maxDisjointArea {ι : Type} (F : Finset ι) (S : ι → Square) : ℝ :=
  sSup {a | ∃ D ⊆ F, (∀ i ∈ D, ∀ j ∈ D, i ≠ j → (S i).InteriorDisjoint (S j)) ∧
    a = ∑ i ∈ D, (S i).area}

/-- The values of `maxDisjointArea` over all finite families of axis-parallel squares whose union
has area one. By scaling, these are exactly the ratios of the largest disjoint-subfamily area to
the area of the union. -/
@[category API, AMS 52]
noncomputable def radoRatios : Set ℝ :=
  {r | ∃ (ι : Type) (F : Finset ι) (S : ι → Square),
    unionArea F S = 1 ∧ r = maxDisjointArea F S}

/-- Rado's constant: the infimum of the largest disjoint-subfamily area over all families of
axis-parallel squares of total area one. -/
@[category API, AMS 52]
noncomputable def radoConstant : ℝ := sInf radoRatios


/-- The area of a square, as a set, is the square of its side length. -/
@[category test, AMS 52]
theorem Square.volume_toSet (S : Square) : volume S.toSet = ENNReal.ofReal S.area := by
  rw [Square.toSet, Measure.volume_eq_prod, Measure.prod_prod, Real.volume_Icc, Real.volume_Icc,
    Square.area, sq, ENNReal.ofReal_mul S.side_pos.le]
  ring_nf

/-- A square is never interior-disjoint from itself. -/
@[category test, AMS 52]
theorem Square.not_interiorDisjoint_self (S : Square) : ¬ S.InteriorDisjoint S := by
  rw [Square.InteriorDisjoint, Set.inter_self, S.volume_toSet]
  rw [Square.area]
  simp only [ENNReal.ofReal_eq_zero, not_le]
  exact pow_pos S.side_pos 2

/-- The unit square $[0,1]^2$. -/
@[category API, AMS 52]
def unitSquare : Square := ⟨0, 0, 1, one_pos⟩

@[category test, AMS 52]
theorem unitSquare_area : unitSquare.area = 1 := by norm_num [unitSquare, Square.area]

/-- If every pairwise interior-disjoint subfamily has total area at most `1`, then so does the
largest one. -/
@[category API, AMS 52]
theorem maxDisjointArea_le {ι : Type} (F : Finset ι) (S : ι → Square)
    (hb : ∀ D ⊆ F, (∀ i ∈ D, ∀ j ∈ D, i ≠ j → (S i).InteriorDisjoint (S j)) →
      ∑ i ∈ D, (S i).area ≤ 1) : maxDisjointArea F S ≤ 1 := by
  apply csSup_le
  · exact ⟨0, ∅, Finset.empty_subset _, by simp, by simp⟩
  · rintro a ⟨D, hD, hdisj, rfl⟩
    exact hb D hD hdisj

/-- For a family consisting of a single square of side `1`, the largest disjoint subfamily has
area `1`. -/
@[category test, AMS 52]
theorem maxDisjointArea_singleton : maxDisjointArea ({()} : Finset Unit) (fun _ => unitSquare) = 1 := by
  apply le_antisymm
  · apply maxDisjointArea_le
    intro D _ _
    rcases Finset.eq_empty_or_nonempty D with h | ⟨x, hx⟩
    · simp [h]
    · have : D = {x} := by
        apply Finset.eq_singleton_iff_unique_mem.mpr
        exact ⟨hx, fun y _ => Subsingleton.elim _ _⟩
      simp [this, unitSquare_area]
  · apply le_csSup
    · refine ⟨1, ?_⟩
      rintro a ⟨D, _, _, rfl⟩
      rcases Finset.eq_empty_or_nonempty D with h | ⟨x, hx⟩
      · simp [h]
      · have : D = {x} := Finset.eq_singleton_iff_unique_mem.mpr ⟨hx, fun y _ => Subsingleton.elim _ _⟩
        simp [this, unitSquare_area]
    · exact ⟨{()}, Finset.Subset.refl _, by simp, by simp [unitSquare_area]⟩

/-- A single unit square has union area `1`. -/
@[category test, AMS 52]
theorem unionArea_singleton : unionArea ({()} : Finset Unit) (fun _ => unitSquare) = 1 := by
  simp only [unionArea, Finset.mem_singleton, Set.iUnion_const]
  rw [unitSquare.volume_toSet, unitSquare_area, ENNReal.ofReal_one]

/-- `1` is one of Rado's ratios, witnessed by a single unit square. -/
@[category test, AMS 52]
theorem one_mem_radoRatios : (1 : ℝ) ∈ radoRatios :=
  ⟨Unit, {()}, fun _ => unitSquare, unionArea_singleton, maxDisjointArea_singleton.symm⟩

/-- Rado's constant is at most `1`. -/
@[category test, AMS 52]
theorem radoConstant_le_one : radoConstant ≤ 1 :=
  csInf_le ⟨0, fun r ⟨_, F, S, _, hr⟩ => by
    rw [hr]; unfold maxDisjointArea; exact Real.sSup_nonneg fun a ⟨D, _, _, ha⟩ => ha ▸ Finset.sum_nonneg fun i _ => sq_nonneg _⟩ one_mem_radoRatios

def rado_covering_problem.answer : ℝ := sorry

/--
**The covering problem of Rado** (Tibor Radó, 1928).

If the union of finitely many axis-parallel squares in the plane has area $1$, what is the
largest total area that a pairwise disjoint subcollection of the squares is guaranteed to have?
Equivalently, what is the infimum, over all such families, of the largest total area of a
pairwise disjoint subfamily? Radó showed that this constant is at least $1/9$ and conjectured
$1/4$; Ajtai (1973) disproved the conjecture by exhibiting a family with ratio less than $1/4$.
The exact value is unknown.
-/
@[category research open, question value, AMS 52]
theorem rado_covering_problem : radoConstant = rado_covering_problem.answer := by
  sorry

end RadoCoveringProblem


