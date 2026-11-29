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
# Erdős Problem 942

*Reference:* [erdosproblems.com/942](https://www.erdosproblems.com/942)
-/

@[expose] public section

open Nat Filter Topology

namespace Erdos942

/--
Let $h(n)$ count the number of powerful integers in $[n^2, (n + 1)^2)$.
-/
def erdos_942.h (n : ℕ) : ℕ := ((Finset.Ico (n ^ 2) ((n + 1) ^ 2)).filter Powerful).card

/--
Is there some constant $c > 0$ such that $h(n) < (\log n)^{c + o(1)}$ and, for infinitely many $n$,
$h(n) > (\log n)^{c - o(1)}$.
-/
@[category research open, question, AMS 11]
theorem erdos_942 : ∃ c > 0, ∃ (o : ℕ → ℝ), o =o[atTop] (1 : ℕ → ℝ) ∧
    (∀ᶠ n in atTop, erdos_942.h n < (Real.log n) ^ (c + o n)) ∧
    {n | erdos_942.h n > (Real.log n) ^ (c - o n)}.Infinite := by
  sorry

/--
It is not hard to prove that $\limsup h(n) = \infty$.
-/
@[category textbook, AMS 11]
theorem erdos_942.variants.limsup :
    atTop.limsup (((fun (n : ℕ) ↦ (n : ℕ∞)) ∘ erdos_942.h)) = ⊤ := by
  have h_pow : ∀ p r : ℕ, Powerful (p ^ 3 * r ^ 2) := by
    intro p r q hq
    rw [Nat.mem_primeFactors] at hq
    rcases hq with ⟨hq_prime, hq_dvd, -⟩
    rcases hq_prime.dvd_mul.mp hq_dvd with h1 | h2
    · have hp : q ∣ p := hq_prime.dvd_of_dvd_pow h1
      exact dvd_mul_of_dvd_left (dvd_trans (pow_dvd_pow_of_dvd hp 2) (pow_dvd_pow p (by omega))) _
    · have hr : q ∣ r := hq_prime.dvd_of_dvd_pow h2
      exact dvd_mul_of_dvd_right (pow_dvd_pow_of_dvd hr 2) _
  have h_inj : ∀ {p₁ p₂ r₁ r₂ : ℕ}, p₁.Prime → p₂.Prime → r₁ ≠ 0 → r₂ ≠ 0 →
      p₁ ^ 3 * r₁ ^ 2 = p₂ ^ 3 * r₂ ^ 2 → p₁ = p₂ := by
    intro p₁ p₂ r₁ r₂ hp₁ hp₂ hr₁ hr₂ heq
    by_contra hne
    have hfac := congrArg (fun n => n.factorization p₁) heq
    rw [Nat.factorization_mul (pow_ne_zero 3 hp₁.ne_zero) (pow_ne_zero 2 hr₁),
      Nat.factorization_mul (pow_ne_zero 3 hp₂.ne_zero) (pow_ne_zero 2 hr₂)] at hfac
    simp only [Finsupp.coe_add, Pi.add_apply, Nat.factorization_pow, Finsupp.coe_smul,
      Pi.smul_apply, smul_eq_mul, hp₁.factorization, hp₂.factorization, Finsupp.single_apply,
      ↓reduceIte, Ne.symm hne] at hfac
    omega
  have h_freq : ∀ M N : ℕ, ∃ n ≥ N, M ≤ erdos_942.h n := by
    intro M N
    let K := 2 * M
    let p : Fin K → ℕ := fun i => Nat.nth Nat.Prime i.1
    have hp_prime : ∀ i : Fin K, (p i).Prime := fun i =>
      Nat.nth_mem_of_infinite Nat.infinite_setOfPred_prime i.1
    have hp_inj : Function.Injective p := fun i j hij =>
      Fin.ext (Nat.nth_injective Nat.infinite_setOfPred_prime hij)
    let α : Fin K → ℝ := fun i => (Real.sqrt ((p i : ℝ) ^ 3))⁻¹
    have hsqrt_pos : ∀ i : Fin K, 0 < Real.sqrt ((p i : ℝ) ^ 3) := fun i =>
      Real.sqrt_pos.mpr (pow_pos (Nat.cast_pos.mpr (hp_prime i).pos) 3)
    have hα_pos : ∀ i : Fin K, 0 < α i := fun i => inv_pos.mpr (hsqrt_pos i)
    let Pmax : ℕ := Finset.univ.sup p
    let Q : ℕ := Pmax ^ 2 + 1
    have hQ_pos : (0 : ℝ) < (Q : ℝ) := by positivity
    have hQ_lt : ∀ i : Fin K, (Q : ℝ)⁻¹ < α i := by
      intro i
      rw [inv_lt_inv₀ hQ_pos (hsqrt_pos i)]
      have hpi_le : p i ≤ Pmax := Finset.le_sup (f := p) (Finset.mem_univ i)
      have h_sq : (p i : ℝ) ^ 3 < (Q : ℝ) ^ 2 := by
        have h1 : (p i : ℝ) ≤ (Pmax : ℝ) := Nat.cast_le.mpr hpi_le
        have h2 : (p i : ℝ) ^ 3 ≤ (Pmax : ℝ) ^ 3 := by gcongr
        have h3 : (Pmax : ℝ) ^ 3 < ((Pmax : ℝ) ^ 2 + 1) ^ 2 := by
          nlinarith [sq_nonneg ((Pmax : ℝ) - 1), sq_nonneg (Pmax : ℝ)]
        have hQ_cast : (Q : ℝ) = (Pmax : ℝ) ^ 2 + 1 := by push_cast [Q]; ring
        rw [hQ_cast]
        linarith
      calc Real.sqrt ((p i : ℝ) ^ 3)
          < Real.sqrt ((Q : ℝ) ^ 2) := Real.sqrt_lt_sqrt (by positivity) h_sq
        _ = (Q : ℝ) := Real.sqrt_sq hQ_pos.le
    let f : Fin (Q ^ K + 1) → (Fin K → Fin Q) := fun k i =>
      let x := ((k.1 * (N + 1) : ℕ) : ℝ) * α i
      ⟨⌊(x - (⌊x⌋₊ : ℝ)) * (Q : ℝ)⌋₊, by
        have hx0 : 0 ≤ x := by positivity
        have hfr_lt : x - (⌊x⌋₊ : ℝ) < 1 := by linarith [Nat.lt_floor_add_one x]
        have hprod_lt : (x - (⌊x⌋₊ : ℝ)) * (Q : ℝ) < (Q : ℝ) := by nlinarith
        exact (Nat.floor_lt (by have := Nat.floor_le hx0; nlinarith)).mpr hprod_lt⟩
    have hcard : Fintype.card (Fin K → Fin Q) < Fintype.card (Fin (Q ^ K + 1)) := by
      simp
    obtain ⟨k₁, k₂, hkne, hfeq⟩ := Fintype.exists_ne_map_eq_of_card_lt f hcard
    have h_ordered : ∃ a b : Fin (Q ^ K + 1), a.1 < b.1 ∧ f a = f b := by
      rcases lt_or_gt_of_ne (Fin.val_ne_of_ne hkne) with hlt | hgt
      · exact ⟨k₁, k₂, hlt, hfeq⟩
      · exact ⟨k₂, k₁, hgt, hfeq.symm⟩
    obtain ⟨a, b, hab, hfab⟩ := h_ordered
    let d : ℕ := (b.1 - a.1) * (N + 1)
    have hd_ge : N + 1 ≤ d := Nat.le_mul_of_pos_left (N + 1) (Nat.sub_pos_of_lt hab)
    let r : Fin K → ℕ := fun i =>
      ⌊((b.1 * (N + 1) : ℕ) : ℝ) * α i⌋₊ - ⌊((a.1 * (N + 1) : ℕ) : ℝ) * α i⌋₊
    have hr_bounds : ∀ i : Fin K,
        (d - 1) ^ 2 < p i ^ 3 * (r i) ^ 2 ∧ p i ^ 3 * (r i) ^ 2 < (d + 1) ^ 2 := by
      intro i
      set x₁ : ℝ := ((a.1 * (N + 1) : ℕ) : ℝ) * α i
      set x₂ : ℝ := ((b.1 * (N + 1) : ℕ) : ℝ) * α i
      have hx₁0 : 0 ≤ x₁ := by positivity
      have hx₂0 : 0 ≤ x₂ := by positivity
      have hx_le : x₁ ≤ x₂ := by
        have : ((a.1 * (N + 1) : ℕ) : ℝ) ≤ ((b.1 * (N + 1) : ℕ) : ℝ) :=
          Nat.cast_le.mpr (Nat.mul_le_mul_right (N + 1) hab.le)
        exact mul_le_mul_of_nonneg_right this (hα_pos i).le
      have hfloor_le : ⌊x₁⌋₊ ≤ ⌊x₂⌋₊ := Nat.floor_mono hx_le
      have hsub_x : x₂ - x₁ = (d : ℝ) * α i := by
        have hba : ((b.1 - a.1 : ℕ) : ℝ) = (b.1 : ℝ) - (a.1 : ℝ) := Nat.cast_sub hab.le
        simp only [x₁, x₂, d]
        push_cast
        rw [hba]
        ring
      have hsub_r : (r i : ℝ) = (⌊x₂⌋₊ : ℝ) - (⌊x₁⌋₊ : ℝ) := Nat.cast_sub hfloor_le
      have hfi : (f a i).1 = (f b i).1 := congrArg (fun g => (g i).1) hfab
      dsimp only [f] at hfi
      have hfr1_nn : 0 ≤ (x₁ - (⌊x₁⌋₊ : ℝ)) * (Q : ℝ) := by
        have := Nat.floor_le hx₁0; nlinarith
      have hfr2_nn : 0 ≤ (x₂ - (⌊x₂⌋₊ : ℝ)) * (Q : ℝ) := by
        have := Nat.floor_le hx₂0; nlinarith
      have h1_lo := Nat.floor_le hfr1_nn
      have h1_hi := Nat.lt_floor_add_one ((x₁ - (⌊x₁⌋₊ : ℝ)) * (Q : ℝ))
      have h2_lo := Nat.floor_le hfr2_nn
      have h2_hi := Nat.lt_floor_add_one ((x₂ - (⌊x₂⌋₊ : ℝ)) * (Q : ℝ))
      rw [← hfi] at h2_lo h2_hi
      have hdiff_lt : ((x₂ - (⌊x₂⌋₊ : ℝ)) - (x₁ - (⌊x₁⌋₊ : ℝ))) * (Q : ℝ) < 1 := by linarith
      have hdiff_gt : -(1 : ℝ) < ((x₂ - (⌊x₂⌋₊ : ℝ)) - (x₁ - (⌊x₁⌋₊ : ℝ))) * (Q : ℝ) := by linarith
      have hdiff_eq : (x₂ - (⌊x₂⌋₊ : ℝ)) - (x₁ - (⌊x₁⌋₊ : ℝ)) = (d : ℝ) * α i - (r i : ℝ) := by
        linarith
      rw [hdiff_eq] at hdiff_lt hdiff_gt
      have hQinv_pos : 0 < (Q : ℝ)⁻¹ := inv_pos.mpr hQ_pos
      have hinv_lt : (d : ℝ) * α i - (r i : ℝ) < (Q : ℝ)⁻¹ := by
        have := mul_lt_mul_of_pos_right hdiff_lt hQinv_pos
        rwa [mul_assoc, mul_inv_cancel₀ hQ_pos.ne', mul_one, one_mul] at this
      have hinv_gt : -(Q : ℝ)⁻¹ < (d : ℝ) * α i - (r i : ℝ) := by
        have := mul_lt_mul_of_pos_right hdiff_gt hQinv_pos
        rwa [mul_assoc, mul_inv_cancel₀ hQ_pos.ne', mul_one, neg_one_mul] at this
      have hα_lt := hQ_lt i
      have hd1_cast : ((d - 1 : ℕ) : ℝ) = (d : ℝ) - 1 := by
        rw [Nat.cast_sub (by omega : 1 ≤ d), Nat.cast_one]
      have hr_gt : ((d - 1 : ℕ) : ℝ) * α i < (r i : ℝ) := by
        rw [hd1_cast]; linarith
      have hr_lt : (r i : ℝ) < ((d + 1 : ℕ) : ℝ) * α i := by
        push_cast; linarith
      have hs := hsqrt_pos i
      have hmul_inv : α i * Real.sqrt ((p i : ℝ) ^ 3) = 1 := inv_mul_cancel₀ hs.ne'
      have hprod_gt : ((d - 1 : ℕ) : ℝ) < (r i : ℝ) * Real.sqrt ((p i : ℝ) ^ 3) := by
        have := mul_lt_mul_of_pos_right hr_gt hs
        rwa [mul_assoc, hmul_inv, mul_one] at this
      have hprod_lt : (r i : ℝ) * Real.sqrt ((p i : ℝ) ^ 3) < ((d + 1 : ℕ) : ℝ) := by
        have := mul_lt_mul_of_pos_right hr_lt hs
        rwa [mul_assoc, hmul_inv, mul_one] at this
      have hsq_eq :
          ((r i : ℝ) * Real.sqrt ((p i : ℝ) ^ 3)) ^ 2 = ((p i ^ 3 * (r i) ^ 2 : ℕ) : ℝ) := by
        rw [mul_pow, Real.sq_sqrt (by positivity)]
        push_cast
        ring
      have hlo_sq : ((d - 1 : ℕ) : ℝ) ^ 2 < ((p i ^ 3 * (r i) ^ 2 : ℕ) : ℝ) := by
        rw [← hsq_eq]
        nlinarith [Nat.cast_nonneg (α := ℝ) (d - 1)]
      have hhi_sq : ((p i ^ 3 * (r i) ^ 2 : ℕ) : ℝ) < ((d + 1 : ℕ) : ℝ) ^ 2 := by
        rw [← hsq_eq]
        have hnn : 0 ≤ (r i : ℝ) * Real.sqrt ((p i : ℝ) ^ 3) := by positivity
        nlinarith
      exact ⟨by exact_mod_cast hlo_sq, by exact_mod_cast hhi_sq⟩
    let S : Finset ℕ := Finset.univ.image (fun i : Fin K => p i ^ 3 * (r i) ^ 2)
    have hS_card : S.card = K := by
      rw [Finset.card_image_of_injective, Finset.card_fin]
      intro i j hij
      have hri : r i ≠ 0 := by
        intro h0
        have := (hr_bounds i).1
        rw [h0] at this
        simp at this
      have hrj : r j ≠ 0 := by
        intro h0
        have := (hr_bounds j).1
        rw [h0] at this
        simp at this
      exact hp_inj (h_inj (hp_prime i) (hp_prime j) hri hrj hij)
    have hS_sub : S ⊆ ((Finset.Ico ((d - 1) ^ 2) (d ^ 2)).filter Powerful) ∪
        ((Finset.Ico (d ^ 2) ((d + 1) ^ 2)).filter Powerful) := by
      intro x hx
      rcases Finset.mem_image.mp hx with ⟨i, -, rfl⟩
      rcases hr_bounds i with ⟨hlo, hhi⟩
      rw [Finset.mem_union]
      by_cases hlt : p i ^ 3 * (r i) ^ 2 < d ^ 2
      · left
        exact Finset.mem_filter.mpr ⟨Finset.mem_Ico.mpr ⟨hlo.le, hlt⟩, h_pow (p i) (r i)⟩
      · right
        exact Finset.mem_filter.mpr ⟨Finset.mem_Ico.mpr ⟨not_lt.mp hlt, hhi⟩, h_pow (p i) (r i)⟩
    have hsum : K ≤ erdos_942.h (d - 1) + erdos_942.h d := by
      calc K = S.card := hS_card.symm
        _ ≤ (((Finset.Ico ((d - 1) ^ 2) (d ^ 2)).filter Powerful) ∪
              ((Finset.Ico (d ^ 2) ((d + 1) ^ 2)).filter Powerful)).card :=
              Finset.card_le_card hS_sub
        _ ≤ ((Finset.Ico ((d - 1) ^ 2) (d ^ 2)).filter Powerful).card +
              ((Finset.Ico (d ^ 2) ((d + 1) ^ 2)).filter Powerful).card :=
              Finset.card_union_le _ _
        _ = erdos_942.h (d - 1) + erdos_942.h d := by
              simp only [erdos_942.h, Nat.sub_add_cancel (by omega : 1 ≤ d)]
    by_cases h1 : M ≤ erdos_942.h (d - 1)
    · exact ⟨d - 1, by omega, h1⟩
    · exact ⟨d, by omega, by omega⟩
  by_contra hne
  obtain ⟨k, hk⟩ := ENat.ne_top_iff_exists.mp hne
  have hle : ((k + 1 : ℕ) : ℕ∞) ≤ atTop.limsup (((fun (n : ℕ) ↦ (n : ℕ∞)) ∘ erdos_942.h)) := by
    apply Filter.le_limsup_of_frequently_le'
    rw [Filter.frequently_atTop]
    intro N
    obtain ⟨n, hn, hM⟩ := h_freq (k + 1) N
    exact ⟨n, hn, Nat.cast_le.mpr hM⟩
  rw [← hk] at hle
  exact Nat.not_succ_le_self k (Nat.cast_le.mp hle)

/--
It is not hard to prove that the density $\delta_l$ of integers for which $h(n) = l$ exists
and satisfies $$\sum_l \delta_l = 1$$.
-/
@[category textbook, AMS 11]
theorem erdos_942.variants.density :
    ∃ δ : ℕ → ℝ, ∀ l, {n | erdos_942.h n = l}.HasDensity (δ l) ∧
    ∑' l, δ l = 1 := by
  sorry

end Erdos942
