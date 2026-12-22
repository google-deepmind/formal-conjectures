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
# The opaque set problem

An *opaque set* (or *barrier*) for a set $K$ in the plane is a set $S$ that meets every straight
line meeting $K$; equivalently, $S$ blocks all lines of sight across $K$. The problem, posed by
Bagemihl in 1959, asks for the shortest opaque set for a given shape, where length is measured by
one-dimensional Hausdorff measure.

The boundary of a bounded convex set is always an opaque set, so the shortest length is at most the
perimeter, and it is always at least half the perimeter. For the closed unit square, the boundary
has length $4$, three sides have length $3$, the Steiner tree of the corners has length
$1 + \sqrt{3} \approx 2.732$, and the best known opaque set has length
$\sqrt{2} + \tfrac12\sqrt{6} \approx 2.639$. It is not known whether this is optimal.

*References:*
- [Wikipedia: Opaque set](https://en.wikipedia.org/wiki/Opaque_set)
- [Wikipedia: List of unsolved problems in mathematics](https://en.wikipedia.org/wiki/List_of_unsolved_problems_in_mathematics)
-/

@[expose] public section

open EuclideanGeometry MeasureTheory

namespace OpaqueSet

/-- A straight line in the plane: the affine span of two distinct points. -/
@[category API, AMS 52]
def IsLine (L : Set ℝ²) : Prop :=
  ∃ a b : ℝ², a ≠ b ∧ L = affineSpan ℝ ({a, b} : Set ℝ²)

/-- `S` is an *opaque set* (barrier) for `K` if every straight line that meets `K` also meets `S`. -/
@[category API, AMS 52]
def IsOpaqueFor (S K : Set ℝ²) : Prop :=
  ∀ L : Set ℝ², IsLine L → (L ∩ K).Nonempty → (L ∩ S).Nonempty

/-- The closed unit square $[0, 1]^2$. -/
@[category API, AMS 52]
def unitSquare : Set ℝ² := {p | p 0 ∈ Set.Icc (0 : ℝ) 1 ∧ p 1 ∈ Set.Icc (0 : ℝ) 1}

/-- The lengths (one-dimensional Hausdorff measures) of the opaque sets for the unit square. -/
@[category API, AMS 52]
def unitSquareOpaqueLengths : Set ENNReal :=
  {v | ∃ S : Set ℝ², IsOpaqueFor S unitSquare ∧ μH[1] S = v}

/-- The length of a shortest opaque set for the unit square (an infimum). -/
@[category API, AMS 52]
noncomputable def opaqueSquareConstant : ENNReal :=
  sInf unitSquareOpaqueLengths

/-- Every set is an opaque set for itself. -/
@[category test, AMS 52]
theorem isOpaqueFor_self (K : Set ℝ²) : IsOpaqueFor K K :=
  fun _ _ h => h

/-- An opaque set for `K` is also an opaque set for any subset of `K`. -/
@[category test, AMS 52]
theorem IsOpaqueFor.mono_right {S K K' : Set ℝ²} (h : IsOpaqueFor S K) (hK : K' ⊆ K) :
    IsOpaqueFor S K' := by
  intro L hL hLK
  obtain ⟨x, hxL, hxK⟩ := hLK
  exact h L hL ⟨x, hxL, hK hxK⟩

/-- A superset of an opaque set for `K` is again an opaque set for `K`. -/
@[category test, AMS 52]
theorem IsOpaqueFor.mono_left {S S' K : Set ℝ²} (h : IsOpaqueFor S K) (hS : S ⊆ S') :
    IsOpaqueFor S' K := by
  intro L hL hLK
  obtain ⟨x, hxL, hxS⟩ := h L hL hLK
  exact ⟨x, hxL, hS hxS⟩

/-- A segment has length equal to the distance between its endpoints. -/
@[category test, AMS 52]
theorem hausdorffMeasure_segment_eq (x y : ℝ²) : μH[1] (segment ℝ x y) = edist x y :=
  hausdorffMeasure_segment x y

/-- A side of the unit square is the segment from $(0,0)$ to $(1,0)$, which has length one. -/
@[category test, AMS 52]
theorem hausdorffMeasure_bottom_side : μH[1] (segment ℝ (!₂[0, 0] : ℝ²) !₂[1, 0]) = 1 := by
  rw [hausdorffMeasure_segment, edist_dist]
  simp [EuclideanSpace.dist_eq, Fin.sum_univ_two]

/-- The unit square is closed. -/
@[category test, AMS 52]
theorem isClosed_unitSquare : IsClosed unitSquare := by
  have hc : Continuous fun p : ℝ² => p 0 := PiLp.continuous_apply 2 _ 0
  have hc' : Continuous fun p : ℝ² => p 1 := PiLp.continuous_apply 2 _ 1
  exact (isClosed_Icc.preimage hc).inter (isClosed_Icc.preimage hc')

/-- The unit square is bounded: it is contained in the closed ball of radius two. -/
@[category test, AMS 52]
theorem unitSquare_subset_closedBall : unitSquare ⊆ Metric.closedBall (0 : ℝ²) 2 := by
  intro p hp
  rw [Metric.mem_closedBall, dist_zero_right]
  obtain ⟨⟨h0, h1⟩, ⟨h2, h3⟩⟩ := hp
  rw [EuclideanSpace.norm_eq]
  have e0 : ‖p 0‖ ^ 2 ≤ 1 := by rw [Real.norm_eq_abs, sq_abs]; nlinarith
  have e1 : ‖p 1‖ ^ 2 ≤ 1 := by rw [Real.norm_eq_abs, sq_abs]; nlinarith
  rw [Real.sqrt_le_left (by norm_num)]
  simp only [Fin.sum_univ_two]
  linarith

/-- A preconnected set that meets both a set and its complement meets its frontier. -/
@[category API, AMS 52]
theorem IsPreconnected.inter_frontier_nonempty {X : Type*} [TopologicalSpace X] {L s : Set X}
    (hL : IsPreconnected L) (h1 : (L ∩ s).Nonempty) (h2 : (L ∩ sᶜ).Nonempty) :
    (L ∩ frontier s).Nonempty := by
  by_contra hne
  rw [Set.not_nonempty_iff_eq_empty] at hne
  have hsub : L ⊆ interior s ∪ interior sᶜ := by
    intro x hx
    by_contra hx'
    have hxf : x ∈ frontier s := by
      rw [frontier, Set.mem_sdiff]
      exact ⟨by_contra fun h => hx' (Or.inr (by rwa [interior_compl])), fun h => hx' (Or.inl h)⟩
    have : x ∈ L ∩ frontier s := ⟨hx, hxf⟩
    rw [hne] at this
    exact this
  have hdisj : Disjoint (interior s) (interior sᶜ) :=
    Set.disjoint_left.2 fun x hx hx' => (interior_subset hx') (interior_subset hx)
  rcases hL.subset_or_subset isOpen_interior isOpen_interior hdisj hsub with h | h
  · obtain ⟨x, hxL, hxs⟩ := h2
    exact hxs (interior_subset (h hxL))
  · obtain ⟨x, hxL, hxs⟩ := h1
    exact (interior_subset (h hxL)) hxs

/-- A straight line is preconnected. -/
@[category API, AMS 52]
theorem IsLine.isPreconnected {L : Set ℝ²} (hL : IsLine L) : IsPreconnected L := by
  obtain ⟨a, b, -, rfl⟩ := hL
  exact ((affineSpan ℝ ({a, b} : Set ℝ²)).convex).isPreconnected

/-- A straight line is not contained in any bounded set. -/
@[category API, AMS 52]
theorem IsLine.exists_notMem_of_isBounded {L B : Set ℝ²} (hL : IsLine L) (hB : Bornology.IsBounded B) :
    ∃ x ∈ L, x ∉ B := by
  obtain ⟨a, b, hab, rfl⟩ := hL
  obtain ⟨R, hR⟩ := hB.subset_closedBall (0 : ℝ²)
  by_contra hcon
  push Not at hcon
  have hd : 0 < dist a b := dist_pos.2 hab
  set t : ℝ := (2 * |R| + 2) / dist a b + 1
  have hx := hcon _ (AffineMap.lineMap_mem_affineSpan_pair t a b)
  have hx' := hR hx
  have ha := hR (hcon a (left_mem_affineSpan_pair ℝ a b))
  rw [Metric.mem_closedBall] at hx' ha
  have hdist : dist (AffineMap.lineMap a b t) a = |t| * dist b a := by
    rw [dist_lineMap_left, Real.norm_eq_abs, dist_comm b a]
  have htri : dist (AffineMap.lineMap a b t) a ≤ 2 * R := by
    calc dist (AffineMap.lineMap a b t) a ≤ dist (AffineMap.lineMap a b t) 0 + dist 0 a :=
          dist_triangle _ _ _
      _ ≤ R + R := by rw [dist_comm (0 : ℝ²) a]; linarith
      _ = 2 * R := by ring
  have ht : 1 ≤ t := by
    have : 0 ≤ (2 * |R| + 2) / dist a b := by positivity
    simp only [t]; linarith
  rw [hdist, abs_of_nonneg (by linarith), dist_comm b a] at htri
  have htval : t * dist a b = 2 * |R| + 2 + dist a b := by
    simp only [t]; field_simp
  nlinarith [le_abs_self R, abs_nonneg R]

/-- The boundary of the unit square is an opaque set for the unit square. -/
@[category test, AMS 52]
theorem isOpaqueFor_frontier_unitSquare : IsOpaqueFor (frontier unitSquare) unitSquare := by
  intro L hL hLK
  have hb : Bornology.IsBounded unitSquare :=
    Metric.isBounded_closedBall.subset unitSquare_subset_closedBall
  obtain ⟨x, hxL, hxB⟩ := hL.exists_notMem_of_isBounded hb
  have hcompl : (L ∩ unitSquareᶜ).Nonempty := ⟨x, hxL, hxB⟩
  obtain ⟨y, hyL, hyF⟩ := IsPreconnected.inter_frontier_nonempty hL.isPreconnected hLK hcompl
  exact ⟨y, hyL, hyF⟩

/-- The length of the shortest opaque set for the unit square is at most the length of its
boundary. -/
@[category test, AMS 52]
theorem opaqueSquareConstant_le_frontier : opaqueSquareConstant ≤ μH[1] (frontier unitSquare) :=
  sInf_le ⟨frontier unitSquare, isOpaqueFor_frontier_unitSquare, rfl⟩

def opaque_square_problem.answer : ENNReal := sorry

/--
**The opaque set problem for the unit square.** What is the length of the shortest opaque set
(barrier) for the closed unit square? The best known opaque set has length
$\sqrt{2} + \tfrac12\sqrt{6} \approx 2.639$, but it is not known whether this is optimal.
-/
@[category research open, question value, AMS 52]
theorem opaque_square_problem : opaqueSquareConstant = opaque_square_problem.answer := by
  sorry

end OpaqueSet
