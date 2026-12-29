/-
Copyright 2025 The Formal Conjectures Authors.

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
# Erdős Problem 633

*Reference:*
* [erdosproblems.com/633](https://www.erdosproblems.com/633)
* [So09] Soifer, Alexander, How Does One Cut a Triangle? I
* [So09c] Soifer, Alexander, Is there anything beyond the solution?
* [BLZ26] Beeson, Michael, Laczkovich, Miklós, and Zhang, Yan,
  [*Solution of Erdős problem 633*](https://arxiv.org/abs/2604.03609).
-/

@[expose] public section

open Affine
open scoped EuclideanGeometry Similar

namespace Erdos633
variable {n : ℕ} {T : Triangle ℝ ℝ²}

variable (n T) in
/-- A triangle is `n`-cuttable if it can be decomposed into `n` congruent triangles. -/
def IsCuttable : Prop :=
  ∃ Ts : Fin n → Triangle ℝ ℝ²,
    (∀ i j, Congruent (Ts i).points (Ts j).points) ∧
      Pairwise (fun i j ↦ Disjoint (Ts i).interior (Ts j).interior) ∧
      ⋃ i, (Ts i).closedInterior = T.closedInterior

/-- A triangle isn't cuttable into zero triangles. -/
@[category API, AMS 5 51]
lemma IsCuttable.ne_zero (hT : IsCuttable n T) : n ≠ 0 := by
  rintro rfl
  obtain ⟨Ts, -, -, hT⟩ := hT
  exact T.closedInterior_nonempty.ne_empty <| by simpa using hT.symm

/-- Every triangle is cuttable into any non-zero square number of congruent triangles. -/
@[category API, AMS 5 51]
protected lemma IsCuttable.sq (hn : n ≠ 0) : IsCuttable (n ^ 2) T := by
  have hn_pos : (0 : ℝ) < n := Nat.cast_pos.mpr (Nat.pos_of_ne_zero hn)
  have hn_ne : (n : ℝ) ≠ 0 := hn_pos.ne'
  have hIcc : ∀ {x y : ℝ}, 0 ≤ x → 0 ≤ y → x + y ≤ 1 →
      ∀ k : Fin 3, (![1 - x - y, x, y] : Fin 3 → ℝ) k ∈ Set.Icc 0 1 := by
    intro x y hx hy hxy k
    fin_cases k
    · exact ⟨by dsimp; linarith only [hxy], by dsimp; linarith only [hx, hy]⟩
    · exact ⟨by dsimp; exact hx, by dsimp; linarith only [hy, hxy]⟩
    · exact ⟨by dsimp; exact hy, by dsimp; linarith only [hx, hxy]⟩
  have hsum3 : ∀ (x y : ℝ), ∑ k : Fin 3, (![1 - x - y, x, y] : Fin 3 → ℝ) k = 1 := by
    intro x y
    rw [Fin.sum_univ_three]
    dsimp
    ring
  let p₀ : ℝ² := T.points 0
  let v₁ : ℝ² := T.points 1 - T.points 0
  let v₂ : ℝ² := T.points 2 - T.points 0
  let mkMap (c a' b' : ℝ) : ℝ² →ᵃ[ℝ] ℝ² :=
    (AffineEquiv.constVAdd ℝ ℝ² (a' • v₁ + b' • v₂)).toAffineMap.comp
      (AffineMap.homothety p₀ c)
  have hmkMap_inj : ∀ {c : ℝ}, c ≠ 0 → ∀ a' b', Function.Injective (mkMap c a' b') := by
    intro c hc a' b' p q hpq
    simp only [mkMap, AffineMap.coe_comp, Function.comp_apply, AffineEquiv.coe_toAffineMap,
      AffineEquiv.constVAdd_apply, AffineMap.homothety_apply, vadd_eq_add, vsub_eq_sub] at hpq
    have h1 : c • (p - p₀) = c • (q - p₀) := add_right_cancel (add_left_cancel hpq)
    have h2 : p - p₀ = q - p₀ := smul_right_injective ℝ² hc h1
    simpa using congr_arg (· + p₀) h2
  have hmkMap_dist : ∀ c a' b' (p q : ℝ²),
      dist (mkMap c a' b' p) (mkMap c a' b' q) = |c| * dist p q := by
    intro c a' b' p q
    have hsub : mkMap c a' b' p - mkMap c a' b' q = c • (p - q) := by
      simp only [mkMap, AffineMap.coe_comp, Function.comp_apply, AffineEquiv.coe_toAffineMap,
        AffineEquiv.constVAdd_apply, AffineMap.homothety_apply, vadd_eq_add, vsub_eq_sub]
      module
    rw [dist_eq_norm, hsub, norm_smul, Real.norm_eq_abs, dist_eq_norm]
  have hcomb : ∀ (w : Fin 3 → ℝ), ∑ k, w k = 1 →
      Finset.univ.affineCombination ℝ T.points w = w 1 • v₁ + w 2 • v₂ + p₀ := by
    intro w hw
    rw [Finset.affineCombination_eq_weightedVSubOfPoint_vadd_of_sum_eq_one _ _ _ hw p₀,
      Finset.weightedVSubOfPoint_apply, Fin.sum_univ_three]
    simp [p₀, v₁, v₂]
  have hmap_comb : ∀ c a' b' (w : Fin 3 → ℝ), ∑ k, w k = 1 →
      mkMap c a' b' (Finset.univ.affineCombination ℝ T.points w) =
        Finset.univ.affineCombination ℝ T.points
          ![1 - (a' + c * w 1) - (b' + c * w 2), a' + c * w 1, b' + c * w 2] := by
    intro c a' b' w hw
    rw [hcomb w hw, hcomb _ (hsum3 _ _)]
    simp only [mkMap, AffineMap.coe_comp, Function.comp_apply, AffineEquiv.coe_toAffineMap,
      AffineEquiv.constVAdd_apply, AffineMap.homothety_apply, Matrix.cons_val_zero,
      Matrix.cons_val_one, Matrix.cons_val_two, Matrix.head_cons,
      Matrix.tail_cons, vadd_eq_add, vsub_eq_sub]
    module
  let cOf (ij : Fin n × Fin n) : ℝ :=
    if ij.1.1 + ij.2.1 < n then (n : ℝ)⁻¹ else -(n : ℝ)⁻¹
  let aOf (ij : Fin n × Fin n) : ℝ :=
    if ij.1.1 + ij.2.1 < n then (ij.1.1 : ℝ) / n else ((n - ij.1.1 : ℕ) : ℝ) / n
  let bOf (ij : Fin n × Fin n) : ℝ :=
    if ij.1.1 + ij.2.1 < n then (ij.2.1 : ℝ) / n else ((n - ij.2.1 : ℕ) : ℝ) / n
  have hcOf_ne : ∀ ij, cOf ij ≠ 0 := by
    intro ij; dsimp only [cOf]; split_ifs <;> simp [hn_ne]
  have hcOf_abs : ∀ ij, |cOf ij| = (n : ℝ)⁻¹ := by
    intro ij; dsimp only [cOf]; split_ifs <;> simp [abs_of_pos hn_pos]
  let e : Fin (n ^ 2) ≃ Fin n × Fin n :=
    (finCongr (sq n)).trans finProdFinEquiv.symm
  let Ts : Fin (n ^ 2) → Triangle ℝ ℝ² := fun idx ↦
    let ij := e idx
    T.map (mkMap (cOf ij) (aOf ij) (bOf ij)) (hmkMap_inj (hcOf_ne ij) (aOf ij) (bOf ij))
  refine ⟨Ts, ?_, ?_, ?_⟩
  · -- Congruence of all subtriangles
    intro idx₁ idx₂
    rw [EuclideanGeometry.triangle_congruent_iff_dist_eq]
    intro k l
    simp only [Ts, Simplex.map_points, Function.comp_apply, hmkMap_dist, hcOf_abs]
  · -- Pairwise disjointness of interiors
    intro idx₁ idx₂ hne
    rw [Set.disjoint_left]
    intro p hp₁ hp₂
    apply hne
    apply e.injective
    set ij₁ := e idx₁
    set ij₂ := e idx₂
    have hp₁' : p ∈ mkMap (cOf ij₁) (aOf ij₁) (bOf ij₁) '' T.interior := by
      simpa [Ts, Simplex.interior, Simplex.setInterior_map] using hp₁
    have hp₂' : p ∈ mkMap (cOf ij₂) (aOf ij₂) (bOf ij₂) '' T.interior := by
      simpa [Ts, Simplex.interior, Simplex.setInterior_map] using hp₂
    rcases hp₁' with ⟨q₁, ⟨w₁, hw₁_sum, hw₁_mem, rfl⟩, hq₁⟩
    rcases hp₂' with ⟨q₂, ⟨w₂, hw₂_sum, hw₂_mem, rfl⟩, hq₂⟩
    rw [hmap_comb _ _ _ w₁ hw₁_sum] at hq₁
    rw [hmap_comb _ _ _ w₂ hw₂_sum] at hq₂
    have heq_w := (T.independent.affineCombination_eq_iff_eq
      (hsum3 _ _) (hsum3 _ _)).mp (hq₁.trans hq₂.symm)
    have hx : aOf ij₁ + cOf ij₁ * w₁ 1 = aOf ij₂ + cOf ij₂ * w₂ 1 := by
      simpa using heq_w 1 (Finset.mem_univ 1)
    have hy : bOf ij₁ + cOf ij₁ * w₁ 2 = bOf ij₂ + cOf ij₂ * w₂ 2 := by
      simpa using heq_w 2 (Finset.mem_univ 2)
    have hw₁0 : 0 < w₁ 0 := (hw₁_mem 0).1
    have hw₁1 : 0 < w₁ 1 := (hw₁_mem 1).1
    have hw₁2 : 0 < w₁ 2 := (hw₁_mem 2).1
    have hw₁12 : w₁ 1 + w₁ 2 < 1 := by
      have h : w₁ 0 + w₁ 1 + w₁ 2 = 1 := by simpa [Fin.sum_univ_three] using hw₁_sum
      linarith only [hw₁0, h]
    have hw₂0 : 0 < w₂ 0 := (hw₂_mem 0).1
    have hw₂1 : 0 < w₂ 1 := (hw₂_mem 1).1
    have hw₂2 : 0 < w₂ 2 := (hw₂_mem 2).1
    have hw₂12 : w₂ 1 + w₂ 2 < 1 := by
      have h : w₂ 0 + w₂ 1 + w₂ 2 = 1 := by simpa [Fin.sum_univ_three] using hw₂_sum
      linarith only [hw₂0, h]
    have hX := congr_arg (fun t ↦ (n : ℝ) * t) hx
    have hY := congr_arg (fun t ↦ (n : ℝ) * t) hy
    dsimp only [cOf, aOf, bOf] at hX hY
    have hmul : ∀ (k : ℕ) (t : ℝ), (n : ℝ) * ((k : ℝ) / n + (n : ℝ)⁻¹ * t) = k + t := by
      intro k t; field_simp [hn_ne]
    have hmul' : ∀ (k : ℕ) (t : ℝ), (n : ℝ) * ((k : ℝ) / n + -(n : ℝ)⁻¹ * t) = k - t := by
      intro k t; field_simp [hn_ne]; ring
    by_cases h₁ : ij₁.1.1 + ij₁.2.1 < n <;> by_cases h₂ : ij₂.1.1 + ij₂.2.1 < n
    · simp only [h₁, h₂, ↓reduceIte, hmul] at hX hY
      have hi : ij₁.1.1 = ij₂.1.1 := by
        have hlt1 : ij₁.1.1 < ij₂.1.1 + 1 := by
          exact_mod_cast (by linarith only [hX, hw₁1, hw₂2, hw₂12] : (ij₁.1.1 : ℝ) < ij₂.1.1 + 1)
        have hlt2 : ij₂.1.1 < ij₁.1.1 + 1 := by
          exact_mod_cast (by linarith only [hX, hw₂1, hw₁2, hw₁12] : (ij₂.1.1 : ℝ) < ij₁.1.1 + 1)
        omega
      have hj : ij₁.2.1 = ij₂.2.1 := by
        have hlt1 : ij₁.2.1 < ij₂.2.1 + 1 := by
          exact_mod_cast (by linarith only [hY, hw₁2, hw₂1, hw₂12] : (ij₁.2.1 : ℝ) < ij₂.2.1 + 1)
        have hlt2 : ij₂.2.1 < ij₁.2.1 + 1 := by
          exact_mod_cast (by linarith only [hY, hw₂2, hw₁1, hw₁12] : (ij₂.2.1 : ℝ) < ij₁.2.1 + 1)
        omega
      exact Prod.ext (Fin.ext hi) (Fin.ext hj)
    · simp only [h₁, h₂, ↓reduceIte, hmul, hmul'] at hX hY
      rw [Nat.cast_sub ij₂.1.2.le] at hX
      rw [Nat.cast_sub ij₂.2.2.le] at hY
      have ha : ij₁.1.1 + ij₂.1.1 = n - 1 := by
        have ha1 : ij₁.1.1 + ij₂.1.1 < n := by
          exact_mod_cast (by linarith only [hX, hw₁1, hw₂1] : (ij₁.1.1 : ℝ) + ij₂.1.1 < n)
        have ha2 : n < ij₁.1.1 + ij₂.1.1 + 2 := by
          exact_mod_cast (by linarith only [hX, hw₁2, hw₁12, hw₂2, hw₂12] : (n : ℝ) < ij₁.1.1 + ij₂.1.1 + 2)
        omega
      have hb : ij₁.2.1 + ij₂.2.1 = n - 1 := by
        have hb1 : ij₁.2.1 + ij₂.2.1 < n := by
          exact_mod_cast (by linarith only [hY, hw₁2, hw₂2] : (ij₁.2.1 : ℝ) + ij₂.2.1 < n)
        have hb2 : n < ij₁.2.1 + ij₂.2.1 + 2 := by
          exact_mod_cast (by linarith only [hY, hw₁1, hw₁12, hw₂1, hw₂12] : (n : ℝ) < ij₁.2.1 + ij₂.2.1 + 2)
        omega
      have haR : (ij₁.1.1 : ℝ) + (ij₂.1.1 : ℝ) = (n : ℝ) - 1 := by
        have := congr_arg (Nat.cast (R := ℝ)) ha
        rw [Nat.cast_add, Nat.cast_sub (Nat.pos_of_ne_zero hn)] at this
        simpa using this
      have hbR : (ij₁.2.1 : ℝ) + (ij₂.2.1 : ℝ) = (n : ℝ) - 1 := by
        have := congr_arg (Nat.cast (R := ℝ)) hb
        rw [Nat.cast_add, Nat.cast_sub (Nat.pos_of_ne_zero hn)] at this
        simpa using this
      linarith only [hX, hY, haR, hbR, hw₁12, hw₂12]
    · simp only [h₁, h₂, ↓reduceIte, hmul, hmul'] at hX hY
      rw [Nat.cast_sub ij₁.1.2.le] at hX
      rw [Nat.cast_sub ij₁.2.2.le] at hY
      have ha : ij₂.1.1 + ij₁.1.1 = n - 1 := by
        have ha1 : ij₂.1.1 + ij₁.1.1 < n := by
          exact_mod_cast (by linarith only [hX, hw₁1, hw₂1] : (ij₂.1.1 : ℝ) + ij₁.1.1 < n)
        have ha2 : n < ij₂.1.1 + ij₁.1.1 + 2 := by
          exact_mod_cast (by linarith only [hX, hw₁2, hw₁12, hw₂2, hw₂12] : (n : ℝ) < ij₂.1.1 + ij₁.1.1 + 2)
        omega
      have hb : ij₂.2.1 + ij₁.2.1 = n - 1 := by
        have hb1 : ij₂.2.1 + ij₁.2.1 < n := by
          exact_mod_cast (by linarith only [hY, hw₁2, hw₂2] : (ij₂.2.1 : ℝ) + ij₁.2.1 < n)
        have hb2 : n < ij₂.2.1 + ij₁.2.1 + 2 := by
          exact_mod_cast (by linarith only [hY, hw₁1, hw₁12, hw₂1, hw₂12] : (n : ℝ) < ij₂.2.1 + ij₁.2.1 + 2)
        omega
      have haR : (ij₂.1.1 : ℝ) + (ij₁.1.1 : ℝ) = (n : ℝ) - 1 := by
        have := congr_arg (Nat.cast (R := ℝ)) ha
        rw [Nat.cast_add, Nat.cast_sub (Nat.pos_of_ne_zero hn)] at this
        simpa using this
      have hbR : (ij₂.2.1 : ℝ) + (ij₁.2.1 : ℝ) = (n : ℝ) - 1 := by
        have := congr_arg (Nat.cast (R := ℝ)) hb
        rw [Nat.cast_add, Nat.cast_sub (Nat.pos_of_ne_zero hn)] at this
        simpa using this
      linarith only [hX, hY, haR, hbR, hw₁12, hw₂12]
    · simp only [h₁, h₂, ↓reduceIte, hmul'] at hX hY
      rw [Nat.cast_sub ij₁.1.2.le, Nat.cast_sub ij₂.1.2.le] at hX
      rw [Nat.cast_sub ij₁.2.2.le, Nat.cast_sub ij₂.2.2.le] at hY
      have hi : ij₁.1.1 = ij₂.1.1 := by
        have hlt1 : ij₁.1.1 < ij₂.1.1 + 1 := by
          exact_mod_cast (by linarith only [hX, hw₁1, hw₂2, hw₂12] : (ij₁.1.1 : ℝ) < ij₂.1.1 + 1)
        have hlt2 : ij₂.1.1 < ij₁.1.1 + 1 := by
          exact_mod_cast (by linarith only [hX, hw₂1, hw₁2, hw₁12] : (ij₂.1.1 : ℝ) < ij₁.1.1 + 1)
        omega
      have hj : ij₁.2.1 = ij₂.2.1 := by
        have hlt1 : ij₁.2.1 < ij₂.2.1 + 1 := by
          exact_mod_cast (by linarith only [hY, hw₁2, hw₂1, hw₂12] : (ij₁.2.1 : ℝ) < ij₂.2.1 + 1)
        have hlt2 : ij₂.2.1 < ij₁.2.1 + 1 := by
          exact_mod_cast (by linarith only [hY, hw₂2, hw₁1, hw₁12] : (ij₂.2.1 : ℝ) < ij₁.2.1 + 1)
        omega
      exact Prod.ext (Fin.ext hi) (Fin.ext hj)
  · -- Union of closed interiors equals T.closedInterior
    apply Set.Subset.antisymm
    · rw [Set.iUnion_subset_iff]
      intro idx p hp
      set ij := e idx
      have hp' : p ∈ mkMap (cOf ij) (aOf ij) (bOf ij) '' T.closedInterior := by
        simpa [Ts, Simplex.closedInterior, Simplex.setInterior_map] using hp
      rcases hp' with ⟨q, ⟨w, hw_sum, hw_mem, rfl⟩, rfl⟩
      rw [hmap_comb _ _ _ w hw_sum]
      rw [T.affineCombination_mem_closedInterior_iff (hsum3 _ _)]
      have hw0 : 0 ≤ w 0 := (hw_mem 0).1
      have hw1 : 0 ≤ w 1 := (hw_mem 1).1
      have hw2 : 0 ≤ w 2 := (hw_mem 2).1
      have hw12 : w 1 + w 2 ≤ 1 := by
        have h : w 0 + w 1 + w 2 = 1 := by simpa [Fin.sum_univ_three] using hw_sum
        linarith only [hw0, h]
      have hbounds : 0 ≤ aOf ij + cOf ij * w 1 ∧ 0 ≤ bOf ij + cOf ij * w 2 ∧
          (aOf ij + cOf ij * w 1) + (bOf ij + cOf ij * w 2) ≤ 1 := by
        dsimp only [cOf, aOf, bOf]
        split_ifs with hlt
        · have hle : (ij.1.1 : ℝ) + (ij.2.1 : ℝ) + 1 ≤ n := by exact_mod_cast hlt
          refine ⟨by positivity, by positivity, ?_⟩
          have : (ij.1.1 : ℝ) / n + (n : ℝ)⁻¹ * w 1 + ((ij.2.1 : ℝ) / n + (n : ℝ)⁻¹ * w 2) =
              ((ij.1.1 : ℝ) + (ij.2.1 : ℝ) + (w 1 + w 2)) / n := by ring
          rw [this, div_le_one hn_pos]
          linarith only [hle, hw12]
        · push Not at hlt
          have hge : (n : ℝ) ≤ (ij.1.1 : ℝ) + (ij.2.1 : ℝ) := by exact_mod_cast hlt
          have hi_ge : (1 : ℝ) ≤ ((n - ij.1.1 : ℕ) : ℝ) := by
            exact_mod_cast (by omega : 1 ≤ n - ij.1.1)
          have hj_ge : (1 : ℝ) ≤ ((n - ij.2.1 : ℕ) : ℝ) := by
            exact_mod_cast (by omega : 1 ≤ n - ij.2.1)
          have hi_eq : ((n - ij.1.1 : ℕ) : ℝ) = (n : ℝ) - (ij.1.1 : ℝ) := Nat.cast_sub ij.1.2.le
          have hj_eq : ((n - ij.2.1 : ℕ) : ℝ) = (n : ℝ) - (ij.2.1 : ℝ) := Nat.cast_sub ij.2.2.le
          refine ⟨?_, ?_, ?_⟩
          · have : ((n - ij.1.1 : ℕ) : ℝ) / n + -(n : ℝ)⁻¹ * w 1 =
                (((n - ij.1.1 : ℕ) : ℝ) - w 1) / n := by ring
            rw [this]
            exact div_nonneg (by linarith only [hi_ge, hw2, hw12]) hn_pos.le
          · have : ((n - ij.2.1 : ℕ) : ℝ) / n + -(n : ℝ)⁻¹ * w 2 =
                (((n - ij.2.1 : ℕ) : ℝ) - w 2) / n := by ring
            rw [this]
            exact div_nonneg (by linarith only [hj_ge, hw1, hw12]) hn_pos.le
          · have : ((n - ij.1.1 : ℕ) : ℝ) / n + -(n : ℝ)⁻¹ * w 1 +
                (((n - ij.2.1 : ℕ) : ℝ) / n + -(n : ℝ)⁻¹ * w 2) =
                ((2 * (n : ℝ) - ((ij.1.1 : ℝ) + (ij.2.1 : ℝ))) - (w 1 + w 2)) / n := by
              rw [hi_eq, hj_eq]; ring
            rw [this, div_le_one hn_pos]
            linarith only [hge, hw1, hw2]
      exact hIcc hbounds.1 hbounds.2.1 hbounds.2.2
    · intro p hp
      rcases hp with ⟨w, hw_sum, hw_mem, rfl⟩
      rw [Set.mem_iUnion]
      have hw0 : 0 ≤ w 0 := (hw_mem 0).1
      have hw1 : 0 ≤ w 1 := (hw_mem 1).1
      have hw2 : 0 ≤ w 2 := (hw_mem 2).1
      have hw12 : w 1 + w 2 ≤ 1 := by
        have h : w 0 + w 1 + w 2 = 1 := by simpa [Fin.sum_univ_three] using hw_sum
        linarith only [hw0, h]
      set X : ℝ := n * w 1
      set Y : ℝ := n * w 2
      have hX0 : 0 ≤ X := by positivity
      have hY0 : 0 ≤ Y := by positivity
      have hXY : X + Y ≤ n := by
        have h : X + Y = n * (w 1 + w 2) := by ring
        rw [h]
        nlinarith only [hn_pos, hw12]
      have hw0_eq : w 0 = 1 - w 1 - w 2 := by
        have h : w 0 + w 1 + w 2 = 1 := by simpa [Fin.sum_univ_three] using hw_sum
        linarith only [h]
      have hup : ∀ (a b : ℕ) (hab : a + b < n),
          (a : ℝ) ≤ X → (b : ℝ) ≤ Y → X + Y ≤ (a : ℝ) + (b : ℝ) + 1 →
          ∃ idx, Finset.univ.affineCombination ℝ T.points w ∈ (Ts idx).closedInterior := by
        intro a b hab haX hbY hXYab
        let ij : Fin n × Fin n := (⟨a, by omega⟩, ⟨b, by omega⟩)
        refine ⟨e.symm ij, ?_⟩
        rw [show (Ts (e.symm ij)).closedInterior =
            mkMap (cOf ij) (aOf ij) (bOf ij) '' T.closedInterior by
          simp [Ts, Simplex.closedInterior, Simplex.setInterior_map]]
        refine ⟨Finset.univ.affineCombination ℝ T.points ![1 - (X - a) - (Y - b), X - a, Y - b],
          ?_, ?_⟩
        · rw [T.affineCombination_mem_closedInterior_iff (hsum3 _ _)]
          exact hIcc (by linarith only [haX]) (by linarith only [hbY]) (by linarith only [hXYab])
        · rw [hmap_comb _ _ _ _ (hsum3 _ _)]
          congr 1
          ext k
          have ha' : aOf ij + cOf ij * (X - a) = w 1 := by
            simp only [aOf, cOf, ij, hab, ↓reduceIte, X]
            field_simp [hn_ne]
            ring
          have hb' : bOf ij + cOf ij * (Y - b) = w 2 := by
            simp only [bOf, cOf, ij, hab, ↓reduceIte, Y]
            field_simp [hn_ne]
            ring
          fin_cases k <;> simp [ha', hb', hw0_eq]
      have hdn : ∀ (a b : ℕ) (hab : a + b + 1 < n),
          X ≤ (a : ℝ) + 1 → Y ≤ (b : ℝ) + 1 → (a : ℝ) + (b : ℝ) + 1 ≤ X + Y →
          ∃ idx, Finset.univ.affineCombination ℝ T.points w ∈ (Ts idx).closedInterior := by
        intro a b hab hXa hYb hXYab
        let ij : Fin n × Fin n := (⟨n - 1 - a, by omega⟩, ⟨n - 1 - b, by omega⟩)
        have hnotlt : ¬ (ij.1.1 + ij.2.1 < n) := by dsimp [ij]; omega
        refine ⟨e.symm ij, ?_⟩
        rw [show (Ts (e.symm ij)).closedInterior =
            mkMap (cOf ij) (aOf ij) (bOf ij) '' T.closedInterior by
          simp [Ts, Simplex.closedInterior, Simplex.setInterior_map]]
        refine ⟨Finset.univ.affineCombination ℝ T.points
            ![1 - ((a : ℝ) + 1 - X) - ((b : ℝ) + 1 - Y), (a : ℝ) + 1 - X, (b : ℝ) + 1 - Y],
          ?_, ?_⟩
        · rw [T.affineCombination_mem_closedInterior_iff (hsum3 _ _)]
          exact hIcc (by linarith only [hXa]) (by linarith only [hYb]) (by linarith only [hXYab])
        · rw [hmap_comb _ _ _ _ (hsum3 _ _)]
          congr 1
          ext k
          have ha_nat : n - ij.1.1 = a + 1 := by dsimp [ij]; omega
          have hb_nat : n - ij.2.1 = b + 1 := by dsimp [ij]; omega
          have ha' : aOf ij + cOf ij * ((a : ℝ) + 1 - X) = w 1 := by
            simp only [aOf, cOf, hnotlt, ↓reduceIte, ha_nat, Nat.cast_add, Nat.cast_one, X]
            field_simp [hn_ne]
            ring
          have hb' : bOf ij + cOf ij * ((b : ℝ) + 1 - Y) = w 2 := by
            simp only [bOf, cOf, hnotlt, ↓reduceIte, hb_nat, Nat.cast_add, Nat.cast_one, Y]
            field_simp [hn_ne]
            ring
          fin_cases k <;> simp [ha', hb', hw0_eq]
      by_cases hXn : X = n
      · exact hup (n - 1) 0 (by omega)
          (by rw [Nat.cast_sub (Nat.pos_of_ne_zero hn)]; simp only [Nat.cast_one]; linarith only [hXn])
          (by simp only [Nat.cast_zero]; exact hY0)
          (by rw [Nat.cast_sub (Nat.pos_of_ne_zero hn)]; simp only [Nat.cast_one, Nat.cast_zero]; linarith only [hXY])
      · by_cases hYn : Y = n
        · exact hup 0 (n - 1) (by omega)
            (by simp only [Nat.cast_zero]; exact hX0)
            (by rw [Nat.cast_sub (Nat.pos_of_ne_zero hn)]; simp only [Nat.cast_one]; linarith only [hYn])
            (by rw [Nat.cast_sub (Nat.pos_of_ne_zero hn)]; simp only [Nat.cast_one, Nat.cast_zero]; linarith only [hXY])
        · have hXlt : X < n := lt_of_le_of_ne (by linarith only [hY0, hXY]) hXn
          have hYlt : Y < n := lt_of_le_of_ne (by linarith only [hX0, hXY]) hYn
          set a := ⌊X⌋₊
          set b := ⌊Y⌋₊
          have ha_le : (a : ℝ) ≤ X := Nat.floor_le hX0
          have hX_lt : X < (a : ℝ) + 1 := Nat.lt_floor_add_one X
          have hb_le : (b : ℝ) ≤ Y := Nat.floor_le hY0
          have hY_lt : Y < (b : ℝ) + 1 := Nat.lt_floor_add_one Y
          have hab_le : a + b ≤ n := by exact_mod_cast (by linarith only [ha_le, hb_le, hXY] : (a : ℝ) + b ≤ n)
          by_cases hab_eq : a + b = n
          · have hab_eqR : (a : ℝ) + (b : ℝ) = n := by exact_mod_cast hab_eq
            have ha_lt : a < n := by exact_mod_cast (lt_of_le_of_lt ha_le hXlt)
            have hb_lt : b < n := by exact_mod_cast (lt_of_le_of_lt hb_le hYlt)
            have ha_pos : 1 ≤ a := by omega
            exact hup (a - 1) b (by omega)
              (by rw [Nat.cast_sub ha_pos]; simp only [Nat.cast_one]; linarith only [ha_le])
              hb_le
              (by rw [Nat.cast_sub ha_pos]; simp only [Nat.cast_one]; linarith only [hXY, hab_eqR])
          · have hab_lt : a + b < n := lt_of_le_of_ne hab_le hab_eq
            by_cases hsum : X + Y ≤ (a : ℝ) + (b : ℝ) + 1
            · exact hup a b hab_lt ha_le hb_le hsum
            · push Not at hsum
              have hab1_lt : a + b + 1 < n := by
                exact_mod_cast (by linarith only [hsum, hXY] : (a : ℝ) + b + 1 < n)
              exact hdn a b hab1_lt hX_lt.le hY_lt.le hsum.le

/-- Every triangle is cuttable into any non-zero square number of congruent triangles. -/
@[category API, AMS 5 51]
lemma IsCuttable.of_isSquare (hn₀ : n ≠ 0) (hn : IsSquare n) : IsCuttable n T := by
  obtain ⟨n, rfl⟩ := hn; rw [← sq]; exact .sq <| by simpa using hn₀

/-- A triangle whose side lengths and angles are integrally independent is cuttable only into
a non-zero square number of congruent triangles. This is proved in [So09c]. -/
@[category research solved, AMS 5 51]
lemma isCuttable_iff_isSquare_of_linearIndependent
    (hTsides : LinearIndependent ℤ
      ![dist (T.points 0) (T.points 1),
        dist (T.points 1) (T.points 2),
        dist (T.points 2) (T.points 0)])
    (hTangles : LinearIndependent ℤ
      ![∠ (T.points 0) (T.points 1) (T.points 2),
        ∠ (T.points 1) (T.points 2) (T.points 0),
        ∠ (T.points 2) (T.points 0) (T.points 1)]) :
    IsCuttable n T ↔ n ≠ 0 ∧ IsSquare n := by
  exact ⟨fun hT ↦ ⟨hT.ne_zero, sorry⟩, fun hn ↦ .of_isSquare hn.1 hn.2⟩

-- The complete classification is too involved to encode as the answer set here.
def erdos_633.answer : Set (Triangle ℝ ℝ²) := sorry

/--
Which triangles can only be decomposed into a square number of congruent triangles?

Beeson, Laczkovich, and Zhang [BLZ26] classify the triangles that can be tiled only into a square
number of congruent triangles, settling this problem. The classification is too involved to encode
in the answer slot here, so the answer is left as `sorry` and the reference records the result.
-/
@[category research solved, question value, AMS 5 51]
lemma erdos_633 : T ∈ erdos_633.answer ↔
    ∀ n, IsCuttable n T → IsSquare n := sorry

variable (n T) in
/-- A triangle is `n`-simili-cuttable if it can be decomposed into `n` similar triangles. -/
def IsSimiliCuttable (n : ℕ) (T : Triangle ℝ ℝ²) : Prop :=
  ∃ Ts : Fin n → Triangle ℝ ℝ²,
    (∀ i j, (Ts i).points ∼ (Ts j).points) ∧
      Pairwise (fun i j ↦ Disjoint (Ts i).interior (Ts j).interior) ∧
      ⋃ i, (Ts i).closedInterior = T.closedInterior

/-- A triangle isn't simili-cuttable into zero triangles. -/
@[category API, AMS 5 51]
lemma IsSimiliCuttable.ne_zero (hT : IsSimiliCuttable n T) : n ≠ 0 := by
  rintro rfl
  obtain ⟨Ts, -, -, hT⟩ := hT
  exact T.closedInterior_nonempty.ne_empty <| by simpa using hT.symm

/-- Every triangle is simili-cuttable into any number of similar triangles, except 0, 2, 3, 5.
This is proved in [So09]. -/
@[category research solved, AMS 5 51,
  formal_proof using lean4 at "https://palomar-registry.org/entry.html?id=PALOMAR-2026-12-19-000077&version=1"]
lemma IsSimiliCuttable.of_ne_zero_two_three_five (hn₀ : n ≠ 0) (hn₂ : n ≠ 2) (hn₃ : n ≠ 3)
    (hn₅ : n ≠ 5) : IsSimiliCuttable n T := sorry

/-- There exists a triangle which isn't simili-cuttable into 0, 2, 3, 5 parts.
This is proved in [So09]. -/
@[category research solved, AMS 5 51]
lemma exists_isSimiliCuttable_iff_ne_zero_two_three_five :
    ∃ T, ∀ n, IsSimiliCuttable n T ↔ n ≠ 0 ∧ n ≠ 2 ∧ n ≠ 3 ∧ n ≠ 5 := sorry

end Erdos633
