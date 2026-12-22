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
# Periodic billiard paths in triangles

*References:*
- [Wikipedia: Triangular billiards](https://en.wikipedia.org/wiki/Triangular_billiards)
- R. E. Schwartz, *Obtuse triangular billiards II: one hundred degrees worth of periodic
  trajectories*, Experiment. Math. 18 (2009), 137–171.

A billiard ball modelled as a point moves in a straight line inside a triangle and reflects off
the sides with the angle of incidence equal to the angle of reflection; if it reaches a corner it
stops. A major open problem asks whether every triangle has a periodic billiard path, i.e. a path
that repeats its position and direction after finitely many reflections.

Every acute triangle has one (the orthic triangle, Fagnano 1775), and so does every right
triangle. Schwartz proved it for every triangle with all angles at most $100°$ (2009), and a
computer-assisted preprint of Tokarsky, Garber, Marinov and Moore (2018) extends this to obtuse
angles up to $112.3°$. A 2026 preprint of Forni claims the result for every polygon, but the claim
is disputed, and the problem is still regarded as open.
-/

@[expose] public section

open Set EuclideanGeometry

namespace TriangularBilliards

/-- The determinant `a₀ b₁ - a₁ b₀`. -/
def det2 (a b : ℝ²) : ℝ := a 0 * b 1 - a 1 * b 0

/-- The dot product of two plane vectors. -/
def dot2 (a b : ℝ²) : ℝ := a 0 * b 0 + a 1 * b 1

/-- The closed triangle with vertices `A`, `B`, `C`, as the convex hull of the three vertices. -/
def triangle (A B C : ℝ²) : Set ℝ² := convexHull ℝ {A, B, C}

/-- `p` lies in the relative interior of the side joining `X` and `Y`. -/
def OnSide (X Y p : ℝ²) : Prop := p ∈ openSegment ℝ X Y

/-- `p` lies on the boundary of the triangle `ABC`, but is not a vertex. -/
def OnBoundaryNotVertex (A B C p : ℝ²) : Prop :=
  OnSide A B p ∨ OnSide B C p ∨ OnSide C A p

/-- The direction of the side of the triangle `ABC` containing the boundary point `p`. -/

noncomputable def sideDir (A B C p : ℝ²) : ℝ² :=
  let _ := Classical.propDecidable
  if p ∈ openSegment ℝ A B then B - A else if p ∈ openSegment ℝ B C then C - B else A - C

/-- The reflection law at a boundary point `p` lying on a side of direction `d`: the incoming
direction `u` and the outgoing direction `v`, both normalised to unit length, have the same
component along the side, while their components across the side are opposite. -/
def Reflects (d u v : ℝ²) : Prop :=
  dot2 (‖u‖⁻¹ • u) d = dot2 (‖v‖⁻¹ • v) d ∧
  det2 d (‖u‖⁻¹ • u) = - det2 d (‖v‖⁻¹ • v)

/-- A *periodic billiard path* in the triangle `ABC` is given by `m ≥ 2` bounce points
`q 0, …, q (m - 1)` (indices taken modulo `m`), each on the boundary but not at a vertex, such
that consecutive bounce points are distinct, the segment between them lies in the triangle and is
not contained in a side, and at each bounce point the reflection law holds. -/
def HasPeriodicBilliardPath (A B C : ℝ²) : Prop :=
  ∃ m : ℕ, 2 ≤ m ∧ ∃ q : ℕ → ℝ²,
    (∀ i, OnBoundaryNotVertex A B C (q i)) ∧
    (∀ i, q i ≠ q (i + 1)) ∧
    (∀ i, segment ℝ (q i) (q (i + 1)) ⊆ triangle A B C) ∧
    (∀ i, ¬ ∃ X Y : ℝ², (X = A ∧ Y = B ∨ X = B ∧ Y = C ∨ X = C ∧ Y = A) ∧
      segment ℝ (q i) (q (i + 1)) ⊆ segment ℝ X Y) ∧
    (∀ i, Reflects (sideDir A B C (q (i + 1))) (q (i + 1) - q i) (q (i + 2) - q (i + 1))) ∧
    (∀ i, q (i + m) = q i)

/--
**Periodic billiard paths in triangles.** Every nondegenerate triangle has a periodic billiard
path.
-/
@[category research open, AMS 37 51]
theorem triangular_billiards (A B C : ℝ²) (h : ¬ Collinear ℝ {A, B, C}) :
    HasPeriodicBilliardPath A B C := by
  sorry

/-! ### Sanity checks -/


/-- $\sqrt 3$. -/
noncomputable def s3 : ℝ := Real.sqrt 3
@[category API, AMS 37 51]
lemma s3_sq : s3 ^ 2 = 3 := Real.sq_sqrt (by norm_num)
@[category API, AMS 37 51]
lemma s3_pos : 0 < s3 := Real.sqrt_pos.mpr (by norm_num)

/-- Vertex $(0,0)$ of the equilateral triangle. -/
noncomputable def EA : ℝ² := !₂[0, 0]
/-- Vertex $(2,0)$ of the equilateral triangle. -/
noncomputable def EB : ℝ² := !₂[2, 0]
/-- Vertex $(1,\sqrt 3)$ of the equilateral triangle. -/
noncomputable def EC : ℝ² := !₂[1, s3]

-- bounce points: midpoint of BC, midpoint of CA, midpoint of AB
/-- The midpoints of the sides of the equilateral triangle, in the order BC, CA, AB. -/
noncomputable def qb (k : ℕ) : ℝ² :=
  if k = 0 then !₂[3 / 2, s3 / 2] else if k = 1 then !₂[1 / 2, s3 / 2] else !₂[1, 0]

/-- The periodic sequence of bounce points through the midpoints. -/
noncomputable def qe (i : ℕ) : ℝ² := qb (i % 3)

@[category API, AMS 37 51]
lemma mk_mem_openSegment {a b : ℝ²} {t : ℝ} (h0 : 0 < t) (h1 : t < 1) :
    !₂[(1 - t) * a 0 + t * b 0, (1 - t) * a 1 + t * b 1] ∈ openSegment ℝ a b := by
  rw [openSegment_eq_image_lineMap]
  refine ⟨t, ⟨h0, h1⟩, ?_⟩
  ext i; fin_cases i <;> simp [AffineMap.lineMap_apply] <;> ring

@[category API, AMS 37 51]
lemma qb0 : qb 0 = !₂[3 / 2, s3 / 2] := by simp [qb]
@[category API, AMS 37 51]
lemma qb1 : qb 1 = !₂[1 / 2, s3 / 2] := by simp [qb]
@[category API, AMS 37 51]
lemma qb2 : qb 2 = !₂[1, 0] := by simp [qb]

@[category API, AMS 37 51]
lemma qb0_mem_BC : qb 0 ∈ openSegment ℝ EB EC := by
  have : qb 0 = !₂[(1 - 1/2) * EB 0 + (1/2) * EC 0, (1 - 1/2) * EB 1 + (1/2) * EC 1] := by
    ext i; fin_cases i <;> simp [qb0, EB, EC] <;> ring
  rw [this]
  exact mk_mem_openSegment (by norm_num) (by norm_num)

@[category API, AMS 37 51]
lemma EA_mem : EA ∈ triangle EA EB EC := subset_convexHull ℝ _ (by simp)
@[category API, AMS 37 51]
lemma EB_mem : EB ∈ triangle EA EB EC := subset_convexHull ℝ _ (by simp)
@[category API, AMS 37 51]
lemma EC_mem : EC ∈ triangle EA EB EC := subset_convexHull ℝ _ (by simp)

@[category API, AMS 37 51]
lemma combo_mem {X Y : ℝ²} (hX : X ∈ triangle EA EB EC) (hY : Y ∈ triangle EA EB EC)
    {t : ℝ} (h0 : 0 ≤ t) (h1 : t ≤ 1) :
    !₂[(1 - t) * X 0 + t * Y 0, (1 - t) * X 1 + t * Y 1] ∈ triangle EA EB EC := by
  refine (convex_convexHull ℝ _).segment_subset hX hY ?_
  rw [segment_eq_image_lineMap]; refine ⟨t, ⟨h0, h1⟩, ?_⟩
  ext i; fin_cases i <;> simp [AffineMap.lineMap_apply] <;> ring

@[category API, AMS 37 51]
lemma qb_mem (k : ℕ) : qb k ∈ triangle EA EB EC := by
  by_cases h0 : k = 0
  · subst h0
    have : qb 0 = !₂[(1 - 1/2) * EB 0 + (1/2) * EC 0, (1 - 1/2) * EB 1 + (1/2) * EC 1] := by
      ext i; fin_cases i <;> simp [qb0, EB, EC] <;> ring
    rw [this]; exact combo_mem EB_mem EC_mem (by norm_num) (by norm_num)
  by_cases h1 : k = 1
  · subst h1
    have : qb 1 = !₂[(1 - 1/2) * EC 0 + (1/2) * EA 0, (1 - 1/2) * EC 1 + (1/2) * EA 1] := by
      ext i; fin_cases i <;> simp [qb1, EA, EC] <;> ring
    rw [this]; exact combo_mem EC_mem EA_mem (by norm_num) (by norm_num)
  · have : qb k = !₂[(1 - 1/2) * EA 0 + (1/2) * EB 0, (1 - 1/2) * EA 1 + (1/2) * EB 1] := by
      ext i; fin_cases i <;> simp [qb, h0, h1, EA, EB]
    rw [this]; exact combo_mem EA_mem EB_mem (by norm_num) (by norm_num)

@[category API, AMS 37 51]
lemma segment_qe_subset : ∀ i, segment ℝ (qe i) (qe (i + 1)) ⊆ triangle EA EB EC := fun _ =>
  (convex_convexHull ℝ _).segment_subset (qb_mem _) (qb_mem _)

@[category API, AMS 37 51]
lemma qe_periodic : ∀ i, qe (i + 3) = qe i := by
  intro i; simp [qe]

@[category API, AMS 37 51]
lemma qe_ne_succ : ∀ i, qe i ≠ qe (i + 1) := by
  intro i
  have hs := s3_pos
  have hi : i % 3 = 0 ∨ i % 3 = 1 ∨ i % 3 = 2 := by omega
  have h1 : (i + 1) % 3 = (i % 3 + 1) % 3 := Nat.add_mod i 1 3
  rcases hi with h | h | h <;> simp only [qe, h1, h] <;> intro he <;>
    have := congrArg (fun p : ℝ² => p 0) he <;> simp [qb] at this <;> norm_num at this

@[category API, AMS 37 51]
lemma side_BC : qb 0 ∈ openSegment ℝ EB EC := by
  have : qb 0 = !₂[(1 - 1/2) * EB 0 + (1/2) * EC 0, (1 - 1/2) * EB 1 + (1/2) * EC 1] := by
    ext i; fin_cases i <;> simp [qb0, EB, EC] <;> ring
  rw [this]; exact mk_mem_openSegment (by norm_num) (by norm_num)
@[category API, AMS 37 51]
lemma side_CA : qb 1 ∈ openSegment ℝ EC EA := by
  have : qb 1 = !₂[(1 - 1/2) * EC 0 + (1/2) * EA 0, (1 - 1/2) * EC 1 + (1/2) * EA 1] := by
    ext i; fin_cases i <;> simp [qb1, EA, EC] <;> ring
  rw [this]; exact mk_mem_openSegment (by norm_num) (by norm_num)
@[category API, AMS 37 51]
lemma side_AB : qb 2 ∈ openSegment ℝ EA EB := by
  have : qb 2 = !₂[(1 - 1/2) * EA 0 + (1/2) * EB 0, (1 - 1/2) * EA 1 + (1/2) * EB 1] := by
    ext i; fin_cases i <;> simp [qb2, EA, EB]
  rw [this]; exact mk_mem_openSegment (by norm_num) (by norm_num)

@[category API, AMS 37 51]
lemma coords_of_mem_openSegment {p a b : ℝ²} (h : p ∈ openSegment ℝ a b) :
    ∃ t : ℝ, 0 < t ∧ t < 1 ∧ p 0 = (1 - t) * a 0 + t * b 0 ∧
      p 1 = (1 - t) * a 1 + t * b 1 := by
  rw [openSegment_eq_image_lineMap] at h
  obtain ⟨t, ht, rfl⟩ := h
  exact ⟨t, ht.1, ht.2, by simp [AffineMap.lineMap_apply]; ring, by simp [AffineMap.lineMap_apply]; ring⟩

-- qb 0 is not on the other sides
@[category API, AMS 37 51]
lemma not_AB_0 : qb 0 ∉ openSegment ℝ EA EB := by
  intro h; obtain ⟨t, ht0, ht1, h0, h1⟩ := coords_of_mem_openSegment h
  simp [qb0, EA, EB] at h0 h1
  nlinarith [s3_pos]
@[category API, AMS 37 51]
lemma not_CA_0 : qb 0 ∉ openSegment ℝ EC EA := by
  intro h; obtain ⟨t, ht0, ht1, h0, h1⟩ := coords_of_mem_openSegment h
  simp [qb0, EA, EC] at h0 h1
  nlinarith [s3_pos]
@[category API, AMS 37 51]
lemma not_BC_1 : qb 1 ∉ openSegment ℝ EB EC := by
  intro h; obtain ⟨t, ht0, ht1, h0, h1⟩ := coords_of_mem_openSegment h
  simp [qb1, EB, EC] at h0 h1
  nlinarith [s3_pos]
@[category API, AMS 37 51]
lemma not_AB_1 : qb 1 ∉ openSegment ℝ EA EB := by
  intro h; obtain ⟨t, ht0, ht1, h0, h1⟩ := coords_of_mem_openSegment h
  simp [qb1, EA, EB] at h0 h1
  nlinarith [s3_pos]
@[category API, AMS 37 51]
lemma not_BC_2 : qb 2 ∉ openSegment ℝ EB EC := by
  intro h; obtain ⟨t, ht0, ht1, h0, h1⟩ := coords_of_mem_openSegment h
  simp [qb2, EB, EC] at h0 h1
  nlinarith [s3_pos]
@[category API, AMS 37 51]
lemma not_CA_2 : qb 2 ∉ openSegment ℝ EC EA := by
  intro h; obtain ⟨t, ht0, ht1, h0, h1⟩ := coords_of_mem_openSegment h
  simp [qb2, EA, EC] at h0 h1
  nlinarith [s3_pos]

@[category API, AMS 37 51]
lemma sideDir_0 : sideDir EA EB EC (qb 0) = EC - EB := by
  unfold sideDir
  let := Classical.propDecidable
  rw [ite_eq_right not_AB_0, ite_eq_left side_BC]
@[category API, AMS 37 51]
lemma sideDir_1 : sideDir EA EB EC (qb 1) = EA - EC := by
  unfold sideDir
  let _ := Classical.propDecidable
  rw [ite_eq_right not_AB_1, ite_eq_right not_BC_1]
@[category API, AMS 37 51]
lemma sideDir_2 : sideDir EA EB EC (qb 2) = EB - EA := by
  unfold sideDir
  let _ := Classical.propDecidable
  rw [ite_eq_left side_AB]

@[category API, AMS 37 51]
lemma norm_eq_one_of {v : ℝ²} {a b : ℝ} (hv : v = !₂[a, b]) (h : a ^ 2 + b ^ 2 = 1) : ‖v‖ = 1 := by
  rw [EuclideanSpace.norm_eq, hv]
  simp [Fin.sum_univ_two, Real.norm_eq_abs, sq_abs]
  rw [h]

@[category API, AMS 37 51]
lemma norm_unit {v : ℝ²} {a b : ℝ} (hv : v = !₂[a, b]) (h : a ^ 2 + b ^ 2 = 1) :
    ‖v‖⁻¹ • v = v := by
  rw [norm_eq_one_of hv h]; simp

@[category API, AMS 37 51]
lemma v01 : qb 1 - qb 0 = !₂[-1, 0] := by
  ext i; fin_cases i <;> simp [qb0, qb1] ; norm_num
@[category API, AMS 37 51]
lemma v12 : qb 2 - qb 1 = !₂[1 / 2, -(s3 / 2)] := by
  ext i; fin_cases i <;> simp [qb1, qb2] ; norm_num
@[category API, AMS 37 51]
lemma v20 : qb 0 - qb 2 = !₂[1 / 2, s3 / 2] := by
  ext i; fin_cases i <;> simp [qb0, qb2] ; norm_num

@[category API, AMS 37 51]
lemma n01 : ‖qb 1 - qb 0‖⁻¹ • (qb 1 - qb 0) = qb 1 - qb 0 :=
  norm_unit v01 (by norm_num)
@[category API, AMS 37 51]
lemma n12 : ‖qb 2 - qb 1‖⁻¹ • (qb 2 - qb 1) = qb 2 - qb 1 :=
  norm_unit v12 (by have := s3_sq; nlinarith [this])
@[category API, AMS 37 51]
lemma n20 : ‖qb 0 - qb 2‖⁻¹ • (qb 0 - qb 2) = qb 0 - qb 2 :=
  norm_unit v20 (by have := s3_sq; nlinarith [this])

@[category API, AMS 37 51]
lemma reflects_1 : Reflects (sideDir EA EB EC (qb 1)) (qb 1 - qb 0) (qb 2 - qb 1) := by
  rw [sideDir_1]
  unfold Reflects
  rw [n01, n12]
  simp only [dot2, det2, v01, v12]
  constructor <;> simp [EA, EC] <;> nlinarith [s3_sq]

@[category API, AMS 37 51]
lemma reflects_2 : Reflects (sideDir EA EB EC (qb 2)) (qb 2 - qb 1) (qb 0 - qb 2) := by
  rw [sideDir_2]
  unfold Reflects
  rw [n12, n20]
  simp only [dot2, det2, v12, v20]
  constructor <;> simp [EA, EB]

@[category API, AMS 37 51]
lemma reflects_0 : Reflects (sideDir EA EB EC (qb 0)) (qb 0 - qb 2) (qb 1 - qb 0) := by
  rw [sideDir_0]
  unfold Reflects
  rw [n20, n01]
  simp only [dot2, det2, v20, v01]
  constructor <;> simp [EB, EC] <;> nlinarith [s3_sq]

@[category API, AMS 37 51]
lemma qe_mod (i : ℕ) : qe i = qb (i % 3) := rfl

@[category API, AMS 37 51]
lemma boundary_qe (i : ℕ) : OnBoundaryNotVertex EA EB EC (qe i) := by
  have hi : i % 3 = 0 ∨ i % 3 = 1 ∨ i % 3 = 2 := by omega
  rcases hi with h | h | h <;> simp only [qe, h]
  · exact Or.inr (Or.inl side_BC)
  · exact Or.inr (Or.inr side_CA)
  · exact Or.inl side_AB

@[category API, AMS 37 51]
lemma not_side_qe (i : ℕ) :
    ¬ ∃ X Y : ℝ², (X = EA ∧ Y = EB ∨ X = EB ∧ Y = EC ∨ X = EC ∧ Y = EA) ∧
      segment ℝ (qe i) (qe (i + 1)) ⊆ segment ℝ X Y := by
  rintro ⟨X, Y, hXY, hsub⟩
  have hp : qe i ∈ segment ℝ X Y := hsub (left_mem_segment ℝ _ _)
  have hq : qe (i + 1) ∈ segment ℝ X Y := hsub (right_mem_segment ℝ _ _)
  obtain ⟨s, hs, hsp⟩ : ∃ t ∈ Icc (0:ℝ) 1, AffineMap.lineMap X Y t = qe i := by
    rw [segment_eq_image_lineMap] at hp; exact hp
  obtain ⟨t, ht, htp⟩ : ∃ t ∈ Icc (0:ℝ) 1, AffineMap.lineMap X Y t = qe (i + 1) := by
    rw [segment_eq_image_lineMap] at hq; exact hq
  have hsx : qe i 0 = (1 - s) * X 0 + s * Y 0 := by
    rw [← hsp]; simp [AffineMap.lineMap_apply]; ring
  have hsy : qe i 1 = (1 - s) * X 1 + s * Y 1 := by
    rw [← hsp]; simp [AffineMap.lineMap_apply]; ring
  have htx : qe (i + 1) 0 = (1 - t) * X 0 + t * Y 0 := by
    rw [← htp]; simp [AffineMap.lineMap_apply]; ring
  have hty : qe (i + 1) 1 = (1 - t) * X 1 + t * Y 1 := by
    rw [← htp]; simp [AffineMap.lineMap_apply]; ring
  have hs3 := s3_pos
  have hi : i % 3 = 0 ∨ i % 3 = 1 ∨ i % 3 = 2 := by omega
  have h1 : (i + 1) % 3 = (i % 3 + 1) % 3 := Nat.add_mod i 1 3
  rcases hXY with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;>
    rcases hi with h | h | h <;> simp only [qe, h1, h] at hsx hsy htx hty <;>
    simp [qb, EA, EB, EC] at hsx hsy htx hty <;> (try rcases hsy) <;> (try rcases hty) <;>
    nlinarith [s3_sq, hs3]

@[category API, AMS 37 51]
lemma qe_cases (i : ℕ) :
    (qe i = qb 0 ∧ qe (i + 1) = qb 1 ∧ qe (i + 2) = qb 2) ∨
    (qe i = qb 1 ∧ qe (i + 1) = qb 2 ∧ qe (i + 2) = qb 0) ∨
    (qe i = qb 2 ∧ qe (i + 1) = qb 0 ∧ qe (i + 2) = qb 1) := by
  have hi : i % 3 = 0 ∨ i % 3 = 1 ∨ i % 3 = 2 := by omega
  have h1 : (i + 1) % 3 = (i % 3 + 1) % 3 := Nat.add_mod i 1 3
  have h2 : (i + 2) % 3 = (i % 3 + 2) % 3 := Nat.add_mod i 2 3
  rcases hi with h | h | h
  · left; simp [qe, h1, h2, h]
  · right; left; simp [qe, h1, h2, h]
  · right; right; simp [qe, h1, h2, h]

@[category API, AMS 37 51]
lemma reflects_qe (i : ℕ) :
    Reflects (sideDir EA EB EC (qe (i + 1))) (qe (i + 1) - qe i) (qe (i + 2) - qe (i + 1)) := by
  rcases qe_cases i with ⟨a, b, c⟩ | ⟨a, b, c⟩ | ⟨a, b, c⟩
  · rw [a, b, c]; exact reflects_1
  · rw [a, b, c]; exact reflects_2
  · rw [a, b, c]; exact reflects_0

/-- The equilateral triangle with vertices $(0,0)$, $(2,0)$, $(1,\sqrt 3)$ has a periodic billiard
path: the path through the midpoints of its sides (Fagnano's orthic triangle), with period $3$. -/
@[category test, AMS 37 51]
theorem hasPeriodicBilliardPath_equilateral : HasPeriodicBilliardPath EA EB EC := by
  refine ⟨3, by norm_num, qe, boundary_qe, ?_, ?_, not_side_qe, reflects_qe, ?_⟩
  · intro i
    have hs := s3_pos
    have hi : i % 3 = 0 ∨ i % 3 = 1 ∨ i % 3 = 2 := by omega
    have h1 : (i + 1) % 3 = (i % 3 + 1) % 3 := Nat.add_mod i 1 3
    rcases hi with h | h | h <;> simp only [qe, h1, h] <;> intro he <;>
      have := congrArg (fun p : ℝ² => p 0) he <;> simp [qb] at this <;> norm_num at this
  · intro i
    exact (convex_convexHull ℝ _).segment_subset (qb_mem _) (qb_mem _)
  · intro i; simp [qe]

/-- The equilateral triangle with vertices $(0,0)$, $(2,0)$, $(1,\sqrt 3)$ is nondegenerate. -/
@[category test, AMS 37 51]
theorem not_collinear_equilateral : ¬ Collinear ℝ {EA, EB, EC} := by
  rw [collinear_iff_exists_forall_eq_smul_vadd]
  rintro ⟨p, v, h⟩
  obtain ⟨r1, hr1⟩ := h EA (by simp)
  obtain ⟨r2, hr2⟩ := h EB (by simp)
  obtain ⟨r3, hr3⟩ := h EC (by simp)
  have e1 := congrArg (fun p : ℝ² => p 0) hr1
  have e2 := congrArg (fun p : ℝ² => p 1) hr1
  have e3 := congrArg (fun p : ℝ² => p 0) hr2
  have e4 := congrArg (fun p : ℝ² => p 1) hr2
  have e5 := congrArg (fun p : ℝ² => p 0) hr3
  have e6 := congrArg (fun p : ℝ² => p 1) hr3
  simp [EA, EB, EC] at e1 e2 e3 e4 e5 e6
  nlinarith [s3_pos]

end TriangularBilliards

#print axioms TriangularBilliards.hasPeriodicBilliardPath_equilateral
#print axioms TriangularBilliards.not_collinear_equilateral
#print axioms TriangularBilliards.triangular_billiards
