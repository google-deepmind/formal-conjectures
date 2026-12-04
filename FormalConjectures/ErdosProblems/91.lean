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
# Erdős Problem 91

*Reference:*
- [Er87b] Erdős, P., Some combinatorial and metric problems in geometry.
  Intuitive geometry (Siófok, 1985) (1987), 167-177.
- [Ko24c] Z. Kovács, A note on Erdős's mysterious remark. arXiv:2412.05190 (2024).
- [erdosproblems.com/91](https://www.erdosproblems.com/91)
-/

@[expose] public section

open Finset EuclideanGeometry Filter

namespace Erdos91

/-- A set $A$ is 'optimal' if it has $n$ points and achieves the minimum distance count. -/
noncomputable def IsOptimal (A : Finset ℝ²) (n : ℕ) : Prop :=
  A.card = n ∧ distinctDistances A = minimalDistinctDistances ℝ² n

/-- Two finite sets of points in $\mathbb{R}^2$ are similar if one can be mapped to the other by a
DilationEquiv. -/
def DilationEquivSimilar (A B : Finset ℝ²) : Prop :=
  ∃ f : ℝ² ≃ᵈ ℝ², (f '' A) = B

/-- Equilateral triangle with unit side length, resting on the x-axis with one vertex at the origin. -/
noncomputable def equiTriangle : Finset ℝ² := {!₂[0, 0], !₂[1, 0], !₂[1 / 2, Real.sqrt 3 / 2]}

noncomputable def unitSquare : Finset ℝ² := {!₂[0, 0], !₂[0, 1], !₂[1, 0], !₂[1, 1]}

/-- Regular 7-gon with unit side length, touching both axes in the first quadrant. -/
noncomputable def circleSeven : Finset ℝ² :=
  let r := 1 / (2 * Real.sin (Real.pi / 7))
  let cx := r * Real.cos (Real.pi / 7)
  let cy := r * Real.sin (4 * Real.pi / 7)
  (Finset.range 7).image fun k : ℕ =>
    !₂[r * Real.cos (2 * Real.pi * ↑k / 7) + cx, r * Real.sin (2 * Real.pi * ↑k / 7) + cy]

/-- Wheel graph on 7 vertices (center + regular hexagon) with unit side length,
touching both axes in the first quadrant. -/
noncomputable def wheelSeven : Finset ℝ² :=
  {!₂[1, Real.sqrt 3 / 2],
   !₂[2, Real.sqrt 3 / 2],
   !₂[3 / 2, Real.sqrt 3],
   !₂[1 / 2, Real.sqrt 3],
   !₂[0, Real.sqrt 3 / 2],
   !₂[1 / 2, 0],
   !₂[3 / 2, 0]}

@[category test, AMS 52]
lemma erdos_91.test.equiTriangle_optimal : IsOptimal equiTriangle 3 := by
  have hcard : equiTriangle.card = 3 := by
    simp [equiTriangle, Finset.mem_insert, Finset.mem_singleton]
  have hdist : distinctDistances equiTriangle = 1 := by
    unfold distinctDistances distanceSet equiTriangle
    have eucl_dist_one_of_sq : ∀ {x y : ℝ²}, dist x y ^ 2 = 1 → dist x y = 1 := by
      intro x y h; nlinarith [dist_nonneg (x := x) (y := y), sq_nonneg (dist x y)]
    have hd01 : dist (!₂[(0 : ℝ), 0]) (!₂[(1 : ℝ), 0]) = 1 := eucl_dist_one_of_sq <| by
      rw [EuclideanSpace.dist_sq_eq, Fin.sum_univ_two]; simp [Real.dist_eq]
    have hd02 : dist (!₂[(0 : ℝ), 0]) (!₂[(1 : ℝ) / 2, Real.sqrt 3 / 2]) = 1 :=
      eucl_dist_one_of_sq <| by
        rw [EuclideanSpace.dist_sq_eq, Fin.sum_univ_two, Real.dist_eq, Real.dist_eq]
        simp only [Matrix.cons_val_zero, Matrix.cons_val_one]
        nlinarith [Real.sq_sqrt (show (3 : ℝ) ≥ 0 by norm_num), Real.sqrt_nonneg 3,
          sq_abs ((0 : ℝ) - 1 / 2), sq_abs ((0 : ℝ) - Real.sqrt 3 / 2)]
    have hd12 : dist (!₂[(1 : ℝ), 0]) (!₂[(1 : ℝ) / 2, Real.sqrt 3 / 2]) = 1 :=
      eucl_dist_one_of_sq <| by
        rw [EuclideanSpace.dist_sq_eq, Fin.sum_univ_two, Real.dist_eq, Real.dist_eq]
        simp only [Matrix.cons_val_zero, Matrix.cons_val_one]
        nlinarith [Real.sq_sqrt (show (3 : ℝ) ≥ 0 by norm_num), Real.sqrt_nonneg 3,
          sq_abs ((1 : ℝ) - 1 / 2), sq_abs ((0 : ℝ) - Real.sqrt 3 / 2)]
    suffices h : ({!₂[(0 : ℝ), 0], !₂[(1 : ℝ), 0], !₂[(1 : ℝ) / 2, Real.sqrt 3 / 2]} :
        Finset ℝ²).offDiag.image (fun (pair : ℝ² × ℝ²) => dist pair.1 pair.2) = {1} by
      simp only [h, Finset.card_singleton]
    refine Finset.eq_singleton_iff_unique_mem.mpr ⟨Finset.mem_image.mpr
      ⟨⟨!₂[0, 0], !₂[1, 0]⟩, by simp [Finset.mem_offDiag], hd01⟩, fun d hd => ?_⟩
    obtain ⟨⟨a, b⟩, hab, rfl⟩ := Finset.mem_image.mp hd
    simp only [Finset.mem_offDiag, Finset.mem_insert, Finset.mem_singleton] at hab
    obtain ⟨ha, hb, _⟩ := hab
    rcases ha with rfl | rfl | rfl <;> rcases hb with rfl | rfl | rfl <;> first
      | contradiction | exact hd01 | exact hd02 | exact hd12
      | (rw [dist_comm]; first | exact hd01 | exact hd02 | exact hd12)
  have hmin : minimalDistinctDistances ℝ² 3 = 1 := by
    unfold minimalDistinctDistances
    apply le_antisymm
    · exact Nat.sInf_le ⟨equiTriangle, hcard, by exact_mod_cast hdist⟩
    · apply le_csInf
      · exact ⟨_, equiTriangle, hcard, rfl⟩
      rintro d ⟨points, hcard', hd⟩
      rw [← show distinctDistances points = d from by exact_mod_cast hd]
      exact Finset.card_pos.mpr ((Finset.card_pos.mp (by rw [Finset.offDiag_card, hcard']; norm_num :
        0 < points.offDiag.card)).image _)
  exact ⟨hcard, by rw [hdist, hmin]⟩

@[category API, AMS 52]
private lemma dist_sq_eq_coords (x y : ℝ²) :
    dist x y ^ 2 = (x 0 - y 0) ^ 2 + (x 1 - y 1) ^ 2 := by
  rw [EuclideanSpace.dist_sq_eq, Fin.sum_univ_two, Real.dist_eq, Real.dist_eq, sq_abs, sq_abs]

private noncomputable def frameSim (p₀ : ℝ²) (d u₀ u₁ s : ℝ) (hd : 0 < d)
    (hu : u₀ ^ 2 + u₁ ^ 2 = 1) (hs : s = 1 ∨ s = -1) : ℝ² ≃ᵈ ℝ² :=
  let hd_ne : d ≠ 0 := hd.ne'
  let toF : ℝ² → ℝ² := fun x =>
    !₂[(u₀ * (x 0 - p₀ 0) + u₁ * (x 1 - p₀ 1)) / d,
       s * (-u₁ * (x 0 - p₀ 0) + u₀ * (x 1 - p₀ 1)) / d]
  let invF : ℝ² → ℝ² := fun y =>
    !₂[p₀ 0 + d * (u₀ * y 0 - s * u₁ * y 1),
       p₀ 1 + d * (u₁ * y 0 + s * u₀ * y 1)]
  { toEquiv :=
      { toFun := toF
        invFun := invF
        left_inv := fun x => by
          ext i; fin_cases i
          · change p₀ 0 + d * (u₀ * ((u₀ * (x 0 - p₀ 0) + u₁ * (x 1 - p₀ 1)) / d) -
              s * u₁ * (s * (-u₁ * (x 0 - p₀ 0) + u₀ * (x 1 - p₀ 1)) / d)) = x 0
            rcases hs with rfl | rfl <;> (field_simp; linear_combination (x 0 - p₀ 0) * hu)
          · change p₀ 1 + d * (u₁ * ((u₀ * (x 0 - p₀ 0) + u₁ * (x 1 - p₀ 1)) / d) +
              s * u₀ * (s * (-u₁ * (x 0 - p₀ 0) + u₀ * (x 1 - p₀ 1)) / d)) = x 1
            rcases hs with rfl | rfl <;> (field_simp; linear_combination (x 1 - p₀ 1) * hu)
        right_inv := fun y => by
          ext i; fin_cases i
          · change (u₀ * (p₀ 0 + d * (u₀ * y 0 - s * u₁ * y 1) - p₀ 0) +
              u₁ * (p₀ 1 + d * (u₁ * y 0 + s * u₀ * y 1) - p₀ 1)) / d = y 0
            field_simp; linear_combination d * y 0 * hu
          · change s * (-u₁ * (p₀ 0 + d * (u₀ * y 0 - s * u₁ * y 1) - p₀ 0) +
              u₀ * (p₀ 1 + d * (u₁ * y 0 + s * u₀ * y 1) - p₀ 1)) / d = y 1
            rcases hs with rfl | rfl <;> (field_simp; linear_combination d * y 1 * hu) }
    edist_eq' := ⟨⟨d⁻¹, by positivity⟩, fun h => inv_ne_zero hd_ne (congrArg Subtype.val h),
      fun x y => by
        have hdist_f : dist (toF x) (toF y) = d⁻¹ * dist x y := by
          refine (sq_eq_sq₀ dist_nonneg (by positivity)).mp ?_
          rw [dist_sq_eq_coords, mul_pow, dist_sq_eq_coords]
          change (((u₀ * (x 0 - p₀ 0) + u₁ * (x 1 - p₀ 1)) / d -
              (u₀ * (y 0 - p₀ 0) + u₁ * (y 1 - p₀ 1)) / d) ^ 2 +
            (s * (-u₁ * (x 0 - p₀ 0) + u₀ * (x 1 - p₀ 1)) / d -
              s * (-u₁ * (y 0 - p₀ 0) + u₀ * (y 1 - p₀ 1)) / d) ^ 2) =
            d⁻¹ ^ 2 * ((x 0 - y 0) ^ 2 + (x 1 - y 1) ^ 2)
          rcases hs with rfl | rfl <;>
            (field_simp; linear_combination ((x 0 - y 0) ^ 2 + (x 1 - y 1) ^ 2) * hu)
        change edist (toF x) (toF y) = _
        rw [edist_dist, edist_dist, hdist_f, ENNReal.ofReal_mul (by positivity),
          ENNReal.ofReal_eq_coe_nnreal (by positivity)]
        rfl⟩ }

@[category test, AMS 52]
lemma erdos_91.test.equiTriangle_unique_optimal :
    ∀ A : Finset ℝ², IsOptimal A 3 → DilationEquivSimilar A equiTriangle := by
  intro A hA
  have heq1 : distinctDistances equiTriangle ≤ 1 :=
    Finset.card_le_one.mpr fun d₁ hd₁ d₂ hd₂ => by
      obtain ⟨⟨a₁, b₁⟩, h₁, rfl⟩ := Finset.mem_image.mp hd₁
      obtain ⟨⟨a₂, b₂⟩, h₂, rfl⟩ := Finset.mem_image.mp hd₂
      have hsq : ∀ p ∈ equiTriangle.offDiag, dist p.1 p.2 ^ 2 = 1 := by
        rintro ⟨x, y⟩ hp
        simp only [equiTriangle, Finset.mem_offDiag, Finset.mem_insert, Finset.mem_singleton] at hp
        rcases hp with ⟨rfl | rfl | rfl, rfl | rfl | rfl, hne⟩ <;> first
          | contradiction
          | (rw [dist_sq_eq_coords]; simp; try nlinarith [Real.sq_sqrt (show (0 : ℝ) ≤ 3 by norm_num)])
      exact (sq_eq_sq₀ dist_nonneg dist_nonneg).mp ((hsq _ h₁).trans (hsq _ h₂).symm)
  have hA1 : distinctDistances A ≤ 1 :=
    hA.2.trans_le (erdos_91.test.equiTriangle_optimal.2.symm.trans_le heq1)
  obtain ⟨p₀, p₁, p₂, h01, h02, h12, rfl⟩ := Finset.card_eq_three.mp hA.1
  let d := dist p₀ p₁
  have hd : 0 < d := dist_pos.mpr h01
  have hd_ne : d ≠ 0 := hd.ne'
  have hpair : ∀ x ∈ ({p₀, p₁, p₂} : Finset ℝ²), ∀ y ∈ ({p₀, p₁, p₂} : Finset ℝ²),
      x ≠ y → dist x y = d := fun x hx y hy hxy =>
    Finset.card_le_one.mp hA1 (dist x y)
      (Finset.mem_image.mpr ⟨(x, y), Finset.mem_offDiag.mpr ⟨hx, hy, hxy⟩, rfl⟩) d
      (Finset.mem_image.mpr ⟨(p₀, p₁), Finset.mem_offDiag.mpr ⟨by simp, by simp, h01⟩, rfl⟩)
  have hd10 : (p₁ 0 - p₀ 0) ^ 2 + (p₁ 1 - p₀ 1) ^ 2 = d ^ 2 := by
    rw [← dist_sq_eq_coords, dist_comm]
  have hd20 : (p₂ 0 - p₀ 0) ^ 2 + (p₂ 1 - p₀ 1) ^ 2 = d ^ 2 := by
    rw [← dist_sq_eq_coords, hpair p₂ (by simp) p₀ (by simp) h02.symm]
  have hd21 : (p₂ 0 - p₁ 0) ^ 2 + (p₂ 1 - p₁ 1) ^ 2 = d ^ 2 := by
    rw [← dist_sq_eq_coords, hpair p₂ (by simp) p₁ (by simp) h12.symm]
  let u₀ := (p₁ 0 - p₀ 0) / d
  let u₁ := (p₁ 1 - p₀ 1) / d
  let w₀ := (p₂ 0 - p₀ 0) / d
  let w₁ := (p₂ 1 - p₀ 1) / d
  have hu : u₀ ^ 2 + u₁ ^ 2 = 1 := by dsimp [u₀, u₁]; field_simp; exact hd10
  have hw : w₀ ^ 2 + w₁ ^ 2 = 1 := by dsimp [w₀, w₁]; field_simp; exact hd20
  have huw : (w₀ - u₀) ^ 2 + (w₁ - u₁) ^ 2 = 1 := by
    have hsub0 : p₂ 0 - p₁ 0 = (p₂ 0 - p₀ 0) - (p₁ 0 - p₀ 0) := by ring
    have hsub1 : p₂ 1 - p₁ 1 = (p₂ 1 - p₀ 1) - (p₁ 1 - p₀ 1) := by ring
    dsimp [u₀, u₁, w₀, w₁]; field_simp; rw [← hsub0, ← hsub1]; exact hd21
  have hdot : u₀ * w₀ + u₁ * w₁ = 1 / 2 := by linarith
  let cr := -u₁ * w₀ + u₀ * w₁
  let s : ℝ := if 0 ≤ cr then 1 else -1
  have hs2 : s ^ 2 = 1 := by dsimp [s]; split_ifs <;> norm_num
  have hscr_nonneg : 0 ≤ s * cr := by dsimp [s]; split_ifs with h <;> linarith
  have hscr_sq : (s * cr) ^ 2 = (Real.sqrt 3 / 2) ^ 2 := by
    rw [div_pow, Real.sq_sqrt (by norm_num)]
    have hlag : cr ^ 2 + (u₀ * w₀ + u₁ * w₁) ^ 2 = (u₀ ^ 2 + u₁ ^ 2) * (w₀ ^ 2 + w₁ ^ 2) := by
      dsimp [cr]; ring
    rw [hdot, hu, hw] at hlag
    linear_combination hs2 * (3 / 4 : ℝ) + s ^ 2 * hlag
  have hscr : s * cr = Real.sqrt 3 / 2 :=
    (sq_eq_sq₀ hscr_nonneg (by positivity)).mp hscr_sq
  have hs_or : s = 1 ∨ s = -1 := by dsimp [s]; split_ifs <;> simp
  let f := frameSim p₀ d u₀ u₁ s hd hu hs_or
  refine ⟨f, ?_⟩
  have hf0 : f p₀ = !₂[0, 0] := by
    ext i; fin_cases i
    · change (u₀ * (p₀ 0 - p₀ 0) + u₁ * (p₀ 1 - p₀ 1)) / d = 0; ring
    · change s * (-u₁ * (p₀ 0 - p₀ 0) + u₀ * (p₀ 1 - p₀ 1)) / d = 0; ring
  have hf1 : f p₁ = !₂[1, 0] := by
    ext i; fin_cases i
    · change (u₀ * (p₁ 0 - p₀ 0) + u₁ * (p₁ 1 - p₀ 1)) / d = 1
      have : u₀ * (p₁ 0 - p₀ 0) + u₁ * (p₁ 1 - p₀ 1) = d := by
        dsimp [u₀, u₁]; field_simp; exact hd10
      rw [this, div_self hd_ne]
    · change s * (-u₁ * (p₁ 0 - p₀ 0) + u₀ * (p₁ 1 - p₀ 1)) / d = 0
      have : -u₁ * (p₁ 0 - p₀ 0) + u₀ * (p₁ 1 - p₀ 1) = 0 := by dsimp [u₀, u₁]; ring
      rw [this, mul_zero, zero_div]
  have hf2 : f p₂ = !₂[1 / 2, Real.sqrt 3 / 2] := by
    ext i; fin_cases i
    · change (u₀ * (p₂ 0 - p₀ 0) + u₁ * (p₂ 1 - p₀ 1)) / d = 1 / 2
      have : (u₀ * (p₂ 0 - p₀ 0) + u₁ * (p₂ 1 - p₀ 1)) / d = u₀ * w₀ + u₁ * w₁ := by
        dsimp [w₀, w₁]; ring
      rw [this, hdot]
    · change s * (-u₁ * (p₂ 0 - p₀ 0) + u₀ * (p₂ 1 - p₀ 1)) / d = Real.sqrt 3 / 2
      have : s * (-u₁ * (p₂ 0 - p₀ 0) + u₀ * (p₂ 1 - p₀ 1)) / d = s * cr := by
        dsimp [cr, w₀, w₁]; ring
      rw [this, hscr]
  simp [equiTriangle, Set.image_insert_eq, hf0, hf1, hf2]

@[category test, AMS 52]
lemma erdos_91.test.unitSquare_optimal : IsOptimal unitSquare 4 := by
  have hcard : unitSquare.card = 4 := by
    simp [unitSquare, Finset.mem_insert, Finset.mem_singleton]
  have hdeq : ∀ {x y : ℝ²} {d : ℝ}, 0 ≤ d →
      (x 0 - y 0) ^ 2 + (x 1 - y 1) ^ 2 = d ^ 2 → dist x y = d := fun hd h =>
    (sq_eq_sq₀ dist_nonneg hd).mp (by rw [dist_sq_eq_coords, h])
  have hdist : distinctDistances unitSquare = 2 := by
    unfold distinctDistances distanceSet
    have hd : ∀ a ∈ unitSquare, ∀ b ∈ unitSquare, a ≠ b →
        dist a b = 1 ∨ dist a b = Real.sqrt 2 := by
      intro a ha b hb hab
      simp only [unitSquare, Finset.mem_insert, Finset.mem_singleton] at ha hb
      rcases ha with rfl | rfl | rfl | rfl <;> rcases hb with rfl | rfl | rfl | rfl
      all_goals first
        | exact absurd rfl hab
        | (left; apply hdeq (by norm_num); simp; done)
        | (right; apply hdeq (Real.sqrt_nonneg 2); simp; norm_num)
    have himg : unitSquare.offDiag.image (fun p : ℝ² × ℝ² => dist p.1 p.2) = {1, Real.sqrt 2} := by
      ext d
      simp only [Finset.mem_image, Finset.mem_offDiag, Finset.mem_insert, Finset.mem_singleton]
      constructor
      · rintro ⟨⟨a, b⟩, ⟨ha, hb, hab⟩, rfl⟩; exact hd a ha b hb hab
      · rintro (rfl | rfl)
        · exact ⟨⟨!₂[0, 0], !₂[1, 0]⟩, by simp [unitSquare], hdeq (by norm_num) (by simp)⟩
        · exact ⟨⟨!₂[0, 0], !₂[1, 1]⟩, by simp [unitSquare],
            hdeq (Real.sqrt_nonneg 2) (by simp; norm_num)⟩
    rw [himg, Finset.card_pair]
    exact fun h => by have := congrArg (· ^ 2) h; norm_num at this
  have hmin : minimalDistinctDistances ℝ² 4 = 2 := by
    unfold minimalDistinctDistances
    apply le_antisymm
    · exact Nat.sInf_le ⟨unitSquare, hcard, hdist⟩
    · apply le_csInf
      · exact ⟨_, unitSquare, hcard, rfl⟩
      rintro m ⟨A, hA4, hm⟩
      by_contra hlt
      have hm1 : distinctDistances A ≤ 1 := by omega
      obtain ⟨p₀, p₁, p₂, p₃, h01, h02, h03, h12, h13, h23, hA⟩ := Finset.card_eq_four.mp hA4
      have hpair_sq : ∀ x ∈ A, ∀ y ∈ A, x ≠ y →
          (x 0 - y 0) ^ 2 + (x 1 - y 1) ^ 2 = dist p₀ p₁ ^ 2 := fun x hx y hy hxy => by
        rw [← dist_sq_eq_coords, Finset.card_le_one.mp (by simpa [distinctDistances, distanceSet] using hm1)
          (dist x y) (Finset.mem_image.mpr ⟨(x, y), Finset.mem_offDiag.mpr ⟨hx, hy, hxy⟩, rfl⟩)
          (dist p₀ p₁) (Finset.mem_image.mpr ⟨(p₀, p₁), Finset.mem_offDiag.mpr
            ⟨by simp [hA], by simp [hA], h01⟩, rfl⟩)]
      have hno4 : ∀ u₀ u₁ v₀ v₁ w₀ w₁ d : ℝ, 0 < d →
          u₀ ^ 2 + u₁ ^ 2 = d ^ 2 → v₀ ^ 2 + v₁ ^ 2 = d ^ 2 → w₀ ^ 2 + w₁ ^ 2 = d ^ 2 →
          (u₀ - v₀) ^ 2 + (u₁ - v₁) ^ 2 = d ^ 2 → (u₀ - w₀) ^ 2 + (u₁ - w₁) ^ 2 = d ^ 2 →
          (v₀ - w₀) ^ 2 + (v₁ - w₁) ^ 2 = d ^ 2 → False := by
        intro u₀ u₁ v₀ v₁ w₀ w₁ d hd hu hv hw huv huw hvw
        have huv' : u₀ * v₀ + u₁ * v₁ = d ^ 2 / 2 := by linarith
        have huw' : u₀ * w₀ + u₁ * w₁ = d ^ 2 / 2 := by linarith
        have hvw' : v₀ * w₀ + v₁ * w₁ = d ^ 2 / 2 := by linarith
        set a := u₀ * v₁ - u₁ * v₀; set b := v₀ * w₁ - v₁ * w₀; set c := w₀ * u₁ - w₁ * u₀
        have ha : 2 * d ^ 2 * a = 0 := by
          linear_combination -3 * a * hw + b * hu + c * hv -
            (3 * b - a) * huw' - (3 * c - a) * hvw' + (b + c) * huv'
        have ha0 : a = 0 := (mul_eq_zero.mp ha).resolve_left (by positivity)
        have hlag : a ^ 2 + (u₀ * v₀ + u₁ * v₁) ^ 2 = (u₀ ^ 2 + u₁ ^ 2) * (v₀ ^ 2 + v₁ ^ 2) := by
          ring
        rw [ha0, huv', hu, hv] at hlag
        linarith only [hlag, pow_pos hd 4]
      exact hno4 (p₁ 0 - p₀ 0) (p₁ 1 - p₀ 1) (p₂ 0 - p₀ 0) (p₂ 1 - p₀ 1)
        (p₃ 0 - p₀ 0) (p₃ 1 - p₀ 1) (dist p₀ p₁) (dist_pos.mpr h01)
        (hpair_sq p₁ (by simp [hA]) p₀ (by simp [hA]) h01.symm)
        (hpair_sq p₂ (by simp [hA]) p₀ (by simp [hA]) h02.symm)
        (hpair_sq p₃ (by simp [hA]) p₀ (by simp [hA]) h03.symm)
        (by linear_combination hpair_sq p₁ (by simp [hA]) p₂ (by simp [hA]) h12)
        (by linear_combination hpair_sq p₁ (by simp [hA]) p₃ (by simp [hA]) h13)
        (by linear_combination hpair_sq p₂ (by simp [hA]) p₃ (by simp [hA]) h23)
  exact ⟨hcard, by rw [hdist, hmin]⟩

@[category test, AMS 52]
lemma erdos_91.test.circleSeven_optimal : IsOptimal circleSeven 7 := by
  sorry

@[category test, AMS 52]
lemma erdos_91.test.wheelSeven_optimal : IsOptimal wheelSeven 7 := by
  sorry

@[category test, AMS 52]
lemma erdos_91.test.dissimilar_circleSeven_wheelSeven :
    ¬DilationEquivSimilar circleSeven wheelSeven := by
  rintro ⟨f, hf⟩
  set r := 1 / (2 * Real.sin (Real.pi / 7))
  set O : ℝ² := !₂[r * Real.cos (Real.pi / 7), r * Real.sin (4 * Real.pi / 7)]
  have hcirc : ∀ p ∈ circleSeven, dist p O ^ 2 = r ^ 2 := by
    intro p hp
    simp only [circleSeven, Finset.mem_image] at hp
    obtain ⟨k, -, rfl⟩ := hp
    rw [dist_sq_eq_coords]
    simp only [O, Matrix.cons_val_zero, Matrix.cons_val_one]
    linear_combination r ^ 2 * Real.cos_sq_add_sin_sq (2 * Real.pi * ↑k / 7)
  have hpre : ∀ q ∈ wheelSeven, ∃ p ∈ circleSeven, f p = q := fun q hq => by
    obtain ⟨p, hp, rfl⟩ := (hf.symm ▸ Finset.mem_coe.mpr hq : q ∈ f '' (circleSeven : Set ℝ²))
    exact ⟨p, Finset.mem_coe.mp hp, rfl⟩
  obtain ⟨a, ha, hfa⟩ := hpre !₂[0, Real.sqrt 3 / 2] (by simp [wheelSeven])
  obtain ⟨b, hb, hfb⟩ := hpre !₂[1, Real.sqrt 3 / 2] (by simp [wheelSeven])
  obtain ⟨c, hc, hfc⟩ := hpre !₂[2, Real.sqrt 3 / 2] (by simp [wheelSeven])
  have hk_ab : (Dilation.ratio f : ℝ) ^ 2 * dist a b ^ 2 = 1 := by
    rw [← mul_pow, ← Dilation.dist_eq, hfa, hfb, dist_sq_eq_coords]; simp
  have hk_bc : (Dilation.ratio f : ℝ) ^ 2 * dist b c ^ 2 = 1 := by
    rw [← mul_pow, ← Dilation.dist_eq, hfb, hfc, dist_sq_eq_coords]; simp; norm_num
  have hk_ac : (Dilation.ratio f : ℝ) ^ 2 * dist a c ^ 2 = 4 := by
    rw [← mul_pow, ← Dilation.dist_eq, hfa, hfc, dist_sq_eq_coords]; simp; norm_num
  have hpar : 2 * dist a b ^ 2 + 2 * dist b c ^ 2 - dist a c ^ 2 = 0 := by
    have h : (Dilation.ratio f : ℝ) ^ 2 *
        (2 * dist a b ^ 2 + 2 * dist b c ^ 2 - dist a c ^ 2) = 0 := by
      linear_combination 2 * hk_ab + 2 * hk_bc - hk_ac
    exact (mul_eq_zero.mp h).resolve_left
      (pow_ne_zero 2 (NNReal.coe_pos.mpr (Dilation.ratio_pos f)).ne')
  have hmid : a 0 + c 0 = 2 * b 0 ∧ a 1 + c 1 = 2 * b 1 := by
    rw [dist_sq_eq_coords, dist_sq_eq_coords, dist_sq_eq_coords] at hpar
    have hsum : (a 0 + c 0 - 2 * b 0) ^ 2 + (a 1 + c 1 - 2 * b 1) ^ 2 = 0 := by
      linear_combination hpar
    constructor <;> nlinarith [sq_nonneg (a 0 + c 0 - 2 * b 0), sq_nonneg (a 1 + c 1 - 2 * b 1)]
  have hca := hcirc a ha; rw [dist_sq_eq_coords] at hca
  have hcb := hcirc b hb; rw [dist_sq_eq_coords] at hcb
  have hcc := hcirc c hc; rw [dist_sq_eq_coords] at hcc
  rw [show c 0 = 2 * b 0 - a 0 by linarith, show c 1 = 2 * b 1 - a 1 by linarith] at hcc
  have hzero : 2 * dist a b ^ 2 = 0 := by
    linear_combination 2 * dist_sq_eq_coords a b + hca + hcc - 2 * hcb
  have hab0 : dist a b ^ 2 = 0 := by linarith
  rw [hab0, mul_zero] at hk_ab
  norm_num at hk_ab

/--
The predicate on $n$ asserting all $A, B\subset \mathbb{R}^2$,
with $\lvert A\rvert=n = \lvert B\rvert$, which minimise the number of distinct points for all sets
with $n$ elements are similar.
-/
def UniqueMinimizer (n : ℕ) : Prop :=
  ∀ A B : Finset ℝ², IsOptimal A n → IsOptimal B n → DilationEquivSimilar A B

/--
Suppose $A\subset \mathbb{R}^2$ has $\lvert A\rvert=n$ and minimises the number of distinct
distances between points in $A$. Prove that for large $n$ there are at least two
(and probably many) such $A$ which are non-similar.
-/
@[category research open, question, AMS 52]
theorem erdos_91 :
    ∀ᶠ n : ℕ in atTop, ¬ UniqueMinimizer n := by
  sorry


set_option linter.style.formal_proof_palomar false in
/--
For $n = 3$ the equilateral triangle is the only such set.
-/
@[category research solved, AMS 52, formal_proof using lean4 at
  "https://github.com/linrock/math-proofs/blob/cd3cf0b176e95209584bf35555a7c0e501255f6e/erdos-91/Solution.lean#L159"]
theorem erdos_91.variants.three : UniqueMinimizer 3 := by
  sorry


set_option linter.style.formal_proof_palomar false in
/--
For $n=4$ the square or two equilateral triangles sharing an edge give two
non-similar examples.
-/
@[category research solved, AMS 52, formal_proof using lean4 at
  "https://github.com/linrock/math-proofs/blob/cd3cf0b176e95209584bf35555a7c0e501255f6e/erdos-91/Solution.lean#L162"]
theorem erdos_91.variants.four : ¬ UniqueMinimizer 4 := by
  sorry


/--
For $n = 5$ the regular pentagon is the unique such set (which has two distinct distances).
Erdős mysteriously remarks in [Er90] this was proved by 'a colleague'. (In [Er87b] this is
described as 'a colleague from Zagreb (unfortunately I do not have his letter)'.)
A published proof of this fact is provided by Kovács [Ko24c].
-/
@[category research solved, AMS 52]
theorem erdos_91.variants.five : UniqueMinimizer 5 := by
  sorry

set_option linter.style.formal_proof_palomar false in
/--
In [Er87b] on p.171 Erdős says that there are at least two non-similar examples for $n = 6$.
-/
@[category research solved, AMS 52, formal_proof using lean4 at
  "https://github.com/linrock/math-proofs/blob/cd3cf0b176e95209584bf35555a7c0e501255f6e/erdos-91/Solution.lean#L165"]
theorem erdos_91.variants.six: ¬ UniqueMinimizer 6 := by
  sorry


set_option linter.style.formal_proof_palomar false in
/--
In [Er87b] on p.171 Erdős says that there are at least two non-similar examples for $n = 7$.
-/
@[category research solved, AMS 52, formal_proof using lean4 at
  "https://github.com/linrock/math-proofs/blob/cd3cf0b176e95209584bf35555a7c0e501255f6e/erdos-91/Solution.lean#L168"]
theorem erdos_91.variants.seven: ¬ UniqueMinimizer 7 := by
  sorry


/--
In [Er87b] on p.171 Erdős says that there are at least two non-similar examples for $n = 8$.
-/
@[category research solved, AMS 52]
theorem erdos_91.variants.eight: ¬ UniqueMinimizer 8 := by
  sorry


/--
In [Er87b] on p.171 Erdős says that there are at least two non-similar examples for $n = 9$.
-/
@[category research solved, AMS 52]
theorem erdos_91.variants.nine: ¬ UniqueMinimizer 9 := by
  sorry

end Erdos91
