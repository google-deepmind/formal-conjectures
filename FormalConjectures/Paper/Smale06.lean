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
# Smale's sixth problem: finiteness of planar relative equilibria

* Stephen Smale, [Mathematical Problems for the Next Century, Problem 6](https://doi.org/10.1007/BF03025291).
* Marshall Hampton and Richard Moeckel, [Finiteness of relative equilibria of the four-body problem](https://doi.org/10.1007/s00222-005-0461-0).

The planar position space is identified with the complex numbers. The center of mass and
the scale are fixed before quotienting by rotations. The general finiteness question is a
proposition below; the two-body case is proved separately.
-/

@[expose] public section

namespace SmaleSix

/-- A collision-free, centered relative equilibrium with moment of inertia
`(1/2) ∑ i, m i * ‖x i‖ ^ 2` normalized to one. -/
def IsRelativeEquilibrium {n : ℕ} (m : Fin n → ℝ) (x : Fin n → ℂ) : Prop :=
  Function.Injective x ∧
  (∑ i, m i • x i) = 0 ∧
  (∑ i, m i * ‖x i‖ ^ 2) = 2 ∧
  ∃ omegaSq : ℝ, 0 < omegaSq ∧ ∀ i,
    (∑ j ∈ Finset.univ.erase i, (m j / ‖x i - x j‖ ^ 3) • (x i - x j)) = omegaSq • x i

/-- Two labeled configurations differ by one common rotation. -/
def SameRotation {n : ℕ} (x y : Fin n → ℂ) : Prop :=
  ∃ u : ℂ, ‖u‖ = 1 ∧ ∀ i, y i = u * x i

/-- Common rotation is an equivalence of labeled configurations. -/
@[category API, AMS 70]
theorem sameRotation_equivalence (n : ℕ) : Equivalence (@SameRotation n) := by
  refine ⟨fun x => ⟨1, by simp, by simp⟩, ?_, ?_⟩
  · intro x y h
    obtain ⟨u, hu, hxy⟩ := h
    have hne : u ≠ 0 := by
      intro hzero
      simp [hzero] at hu
    refine ⟨u⁻¹, by simp [norm_inv, hu], fun i => ?_⟩
    rw [hxy i, ← mul_assoc, inv_mul_cancel₀ hne, one_mul]
  · intro x y z hxy hyz
    obtain ⟨u, hu, hxy⟩ := hxy
    obtain ⟨v, hv, hyz⟩ := hyz
    exact ⟨v * u, by simp [hv, hu], fun i => by rw [hyz i, hxy i, mul_assoc]⟩

/-- The quotient relation on normalized relative equilibria, identifying rotations only. -/
def rotationSetoid {n : ℕ} (m : Fin n → ℝ) :
    Setoid {x : Fin n → ℂ // IsRelativeEquilibrium m x} where
  r x y := SameRotation x.val y.val
  iseqv :=
    ⟨fun _ => (sameRotation_equivalence n).refl _,
      fun h => (sameRotation_equivalence n).symm h,
      fun h₁ h₂ => (sameRotation_equivalence n).trans h₁ h₂⟩

/-- Smale's sixth problem, stated as finiteness of the normalized planar rotation quotient
for each fixed list of positive masses. This proposition is not proved here. -/
def planarRelativeEquilibriaFinite : Prop :=
  ∀ (n : ℕ) (m : Fin n → ℝ), (∀ i, 0 < m i) → Finite (Quotient (rotationSetoid m))

/-- Smale's sixth problem asks whether there are finitely many normalized planar relative
    equilibria up to rotation for each fixed list of positive masses. -/
@[category research open, AMS 70, question]
theorem smale_6 : planarRelativeEquilibriaFinite := by
  sorry

/-- Every pair of two-body normalized relative equilibria differs by a rotation. -/
@[category API, AMS 70]
theorem relativeEquilibria_two_sameRotation (m : Fin 2 → ℝ) (hm : ∀ i, 0 < m i)
    {x y : Fin 2 → ℂ} (hx : IsRelativeEquilibrium m x) (hy : IsRelativeEquilibrium m y) :
    SameRotation x y := by
  let r : ℝ := -(m 0 / m 1)
  have hpos : 0 < m 0 + m 1 * ‖r‖ ^ 2 :=
    add_pos_of_pos_of_nonneg (hm 0) (mul_nonneg (hm 1).le (sq_nonneg _))
  have second (z : Fin 2 → ℂ) (hz : IsRelativeEquilibrium m z) : z 1 = r • z 0 := by
    have h := hz.2.1
    rw [Fin.sum_univ_two] at h
    have h' : m 1 • z 1 = -(m 0 • z 0) :=
      eq_neg_iff_add_eq_zero.mpr (by rw [add_comm]; exact h)
    calc
      z 1 = (m 1)⁻¹ • (m 1 • z 1) := by
        rw [smul_smul, inv_mul_cancel₀ (hm 1).ne', one_smul]
      _ = r • z 0 := by
        rw [h', ← neg_smul, smul_smul]
        congr 1
        simp [r, div_eq_mul_inv, mul_comm]
  have normSquare (z : Fin 2 → ℂ) (hz : IsRelativeEquilibrium m z) :
      (m 0 + m 1 * ‖r‖ ^ 2) * ‖z 0‖ ^ 2 = 2 := by
    have h := hz.2.2.1
    rw [Fin.sum_univ_two, second z hz, norm_smul] at h
    linear_combination h
  have hnorm : ‖x 0‖ = ‖y 0‖ := by
    have h := (normSquare x hx).trans (normSquare y hy).symm
    have hsq := mul_left_cancel₀ hpos.ne' h
    nlinarith [norm_nonneg (x 0), norm_nonneg (y 0)]
  have hx0 : x 0 ≠ 0 := by
    intro h
    have hh := normSquare x hx
    norm_num [h] at hh
  refine ⟨y 0 / x 0, ?_, ?_⟩
  · rw [norm_div, hnorm.symm, div_self (norm_ne_zero_iff.mpr hx0)]
  · intro i
    fin_cases i
    · simp [hx0]
    · change y 1 = (y 0 / x 0) * x 1
      rw [second y hy, second x hx, mul_smul_comm, div_mul_cancel₀ _ hx0]

/-- There are finitely many two-body normalized relative equilibria modulo rotations. -/
@[category textbook, AMS 70]
theorem relativeEquilibria_two_finite (m : Fin 2 → ℝ) (hm : ∀ i, 0 < m i) :
    Finite (Quotient (rotationSetoid m)) := by
  let : Subsingleton (Quotient (rotationSetoid m)) :=
    ⟨fun a b => Quotient.inductionOn₂ a b (fun x y =>
      Quotient.sound (relativeEquilibria_two_sameRotation m hm x.property y.property))⟩
  infer_instance

end SmaleSix
