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
# Removing one ball from a triangular rack

Arrange balls of unit diameter in $k$ rows of lengths $1,\ldots,k$. Their centers span
an equilateral triangle of side $k-1$. The conjecture says that after removing one ball,
no rearrangement puts all remaining centers in a smaller equilateral triangle.

Oler proved optimality for the full array and asked about removing one point.
Graham and Lubachevsky attribute the conjecture to Newman among others.

*References:*
- R. L. Graham and B. D. Lubachevsky,
  [Dense Packings of Equal Disks in an Equilateral Triangle](https://arxiv.org/abs/math/0406252),
  abstract and Sections 1 and 6.
- N. Oler, [A finite packing problem](https://doi.org/10.4153/CMB-1961-018-7), p. 155.
- P. Amore, [Circle packing in regular polygons](https://arxiv.org/abs/2212.12287), footnote 2.
-/

@[expose] public section

open scoped EuclideanGeometry

namespace Arxiv.«math.0406252»

/-- The centers in $P$ are at least one unit apart and lie in a closed equilateral
triangle of side $s$. The three vertices need not be centers. -/
def IsTriangularPacking (P : Finset ℝ²) (s : ℝ) : Prop :=
  (P : Set ℝ²).Pairwise (fun x y => 1 ≤ dist x y) ∧
    ∃ V : Finset ℝ², V.card = 3 ∧ (V : Set ℝ²).Pairwise (fun x y => dist x y = s) ∧
      (P : Set ℝ²) ⊆ convexHull ℝ (V : Set ℝ²)

/-- The first case $k=2$ follows because the distance between two centers is at most
the distance between some two vertices. -/
@[category API, AMS 52]
theorem IsTriangularPacking.one_le_side {P : Finset ℝ²} {s : ℝ}
    (h : IsTriangularPacking P s) (hP : 1 < P.card) : 1 ≤ s := by
  obtain ⟨hsep, V, _, hside, hsub⟩ := h
  obtain ⟨x, hx, y, hy, hxy⟩ := Finset.one_lt_card.mp hP
  obtain ⟨u, hu, v, hv, huv⟩ := convexHull_exists_dist_ge2 (hsub hx) (hsub hy)
  have hd : 1 ≤ dist u v := (hsep hx hy hxy).trans huv
  exact hd.trans_eq (hside hu hv (dist_pos.mp (lt_of_lt_of_le zero_lt_one hd)))

/-- Two centers cannot fit in any equilateral triangle of side less than one. -/
@[category test, AMS 52]
theorem two_centers_do_not_fit {P : Finset ℝ²} (hP : P.card = Nat.triangular 2 - 1)
    {s : ℝ} (hs : s < 1) : ¬ IsTriangularPacking P s := by
  intro h
  exact hs.not_ge (h.one_le_side (by rw [hP]; decide))

/-- Two vertices of the unit equilateral triangle attain the bound. -/
@[category test, AMS 52]
theorem two_centers_fit : ∃ P : Finset ℝ², P.card = 2 ∧ IsTriangularPacking P 1 := by
  let a : ℝ² := !₂[0, 0]
  let b : ℝ² := !₂[1, 0]
  let c : ℝ² := !₂[1 / 2, Real.sqrt 3 / 2]
  have unit {x y : ℝ²} (h : (x 0 - y 0) ^ 2 + (x 1 - y 1) ^ 2 = 1) : dist x y = 1 := by
    apply (sq_eq_sq₀ dist_nonneg zero_le_one).mp
    rw [EuclideanSpace.dist_sq_eq, Fin.sum_univ_two, Real.dist_eq, Real.dist_eq, sq_abs,
      sq_abs, h, one_pow]
  have hab : dist a b = 1 := unit (by norm_num [a, b])
  have hac : dist a c = 1 := unit (by norm_num [a, c, div_pow, Real.sq_sqrt])
  have hbc : dist b c = 1 := unit (by norm_num [b, c, div_pow, Real.sq_sqrt])
  have ne {x y : ℝ²} (h : dist x y = 1) : x ≠ y := dist_pos.mp (by rw [h]; exact zero_lt_one)
  refine ⟨{a, b}, Finset.card_pair (ne hab), ?_, {a, b, c}, ?_, ?_, ?_⟩
  · rw [Finset.coe_pair, Set.pairwise_pair]
    exact fun _ => ⟨hab.ge, ((dist_comm b a).trans hab).ge⟩
  · exact Finset.card_triple_eq_three_iff.mpr ⟨ne hab, ne hac, ne hbc⟩
  · rw [Finset.coe_insert, Finset.coe_pair, Set.pairwise_insert, Set.pairwise_pair]
    refine ⟨fun _ => ⟨hbc, (dist_comm c b).trans hbc⟩, ?_⟩
    intro x hx _
    simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hx
    rcases hx with rfl | rfl
    · exact ⟨hab, (dist_comm b a).trans hab⟩
    · exact ⟨hac, (dist_comm c a).trans hac⟩
  · refine Set.Subset.trans ?_ (subset_convexHull ℝ _)
    rw [Finset.coe_pair, Finset.coe_insert, Finset.coe_pair]
    exact Set.insert_subset (by simp) (Set.singleton_subset_iff.mpr (by simp))

/-- Removing the only ball leaves no centers, while a five-row rack leaves fourteen. -/
@[category test, AMS 52]
theorem center_counts : Nat.triangular 1 - 1 = 0 ∧ Nat.triangular 5 - 1 = 14 := by decide

/-- For $k\ge 2$, any equilateral triangle containing $k(k+1)/2-1$ points at pairwise
distances at least one has side length at least $k-1$. -/
@[category research open, AMS 52]
theorem triangular_packing (k : ℕ) (hk : 2 ≤ k) (P : Finset ℝ²) (s : ℝ)
    (hP : P.card = Nat.triangular k - 1) (h : IsTriangularPacking P s) :
    (k : ℝ) - 1 ≤ s := by
  sorry

end Arxiv.«math.0406252»
