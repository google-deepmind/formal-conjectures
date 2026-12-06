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
# Erdős Problem 697

*Reference:*
 - [erdosproblems.com/697](https://www.erdosproblems.com/697)
 - [Ha92] Hall, R. R., On some conjectures of Erdős in Astérisque. I. J. Number Theory (1992),
    313--319.
-/

@[expose] public section

open Filter Set Real
open scoped Topology

namespace Erdos697

set_option linter.style.ams_attribute false in
set_option linter.style.category_attribute false in
private theorem hasDensity_of_periodic_count (p : ℕ) (hp : 0 < p) (P : ℕ → Prop)
    [DecidablePred P]
    (hP : ∀ n, P (n + p) ↔ P n) :
    {n | P n}.HasDensity ((Nat.count P p : ℝ) / p) := by
  classical
  let count := Nat.count P
  have step n : count (n + p) = count n + count p := by
    simp [count, Nat.count_add', hP]
  have blocks (q r) : count (q * p + r) = q * count p + count r := by
    induction q with
    | zero => simp
    | succ q ih =>
      rw [Nat.succ_mul, add_right_comm, step, ih, Nat.succ_mul]
      ac_rfl
  have decompose (n) : count n = n / p * count p + count (n % p) := by
    simpa [Nat.div_add_mod, mul_comm] using blocks (n / p) (n % p)
  have full := (tendsto_nat_floor_mul_div_atTop (a := (p : ℝ)⁻¹) (by positivity)).comp
    tendsto_natCast_atTop_atTop
  simp only [Function.comp_def, ← div_eq_inv_mul, Nat.floor_div_eq_div] at full
  have rest := squeeze_zero (f := fun n => (count (n % p) : ℝ) / n)
    (fun _ => by positivity) (fun n => by gcongr; exact Nat.count_le P)
    (tendsto_mod_div_atTop_nhds_zero_nat hp)
  have card (n) : ({k | P k} ∩ Iio n).ncard = count n := by
    unfold count
    rw [Nat.count_eq_card_filter_range, ← ncard_coe_finset]
    congr 1
    ext k
    simp [and_comm]
  have lim := (full.mul_const (count p : ℝ)).add rest
  rw [add_zero] at lim
  have lim' : Tendsto (fun n =>
      ((n / p : ℕ) : ℝ) / n * (count p : ℝ) + (count (n % p) : ℝ) / n) atTop
      (𝓝 ((count p : ℝ) / p)) := by
    simpa [div_eq_inv_mul, mul_comm, mul_left_comm, mul_assoc] using lim
  rw [HasDensity]
  refine lim'.congr fun n => ?_
  simp only [partialDensity, inter_univ, univ_inter, ncard_Iio_nat, card]
  rw [decompose n]
  push_cast
  ring

/-- For each $m$ and $\alpha$, the density of the set of integers which are divisible by
some $d \equiv 1 \pmod{m}$ with $1 < d < \exp (m ^ \alpha)$ exists. -/
@[category research solved, AMS 11]
theorem density_exists (m : ℕ) (α : ℝ) : ∃ δ, HasDensity
    {n : ℕ | ∃ d, d ≡ 1 [MOD m] ∧ (d : ℝ) ∈ Set.Ioo 1 (exp (m ^ α)) ∧ d ∣ n} δ := by
  classical
  let B := exp ((m : ℝ) ^ α)
  let period := (⌈B⌉₊).factorial
  let P (n : ℕ) := ∃ d : ℕ, d ≡ 1 [MOD m] ∧ (d : ℝ) ∈ Ioo 1 B ∧ d ∣ n
  refine ⟨(Nat.count P period : ℝ) / period,
    hasDensity_of_periodic_count period (Nat.factorial_pos _) P fun n => ?_⟩
  refine exists_congr fun d => and_congr_right fun _ => and_congr_right fun hd => ?_
  have hdvd : d ∣ (⌈B⌉₊).factorial :=
    Nat.dvd_factorial (by exact_mod_cast zero_lt_one.trans hd.1)
      (Nat.lt_ceil.mpr hd.2).le
  exact (Nat.dvd_add_iff_left hdvd).symm

/-- For each $m$ and $\alpha$, $\delta (m, \alpha)$ is the density of the set of integers which are
divisible by some $d \equiv 1 \pmod{m}$ with $1 < d < exp (m ^ \alpha)$ exists. -/
noncomputable def δ (m : ℕ) (α : ℝ) : ℝ := (density_exists m α).choose

/-- $\delta < \frac{m ^ \alpha + 1}{m}$. This shows that
$lim_{m\rightarrow\infty} \delta (m, \alpha) = 0$ for $\alpha < 1$.
At $m = 0$, both sides are 0, so the strict bound requires $m > 0$.
-/
@[category research solved, AMS 11]
theorem erdos_697.variants.delta_lt (m : ℕ) (α : ℝ) (hm : 0 < m) : δ m α < (m ^ α + 1) / m := by
  classical
  let B := exp ((m : ℝ) ^ α)
  let top := ⌈B⌉₊
  let period := top.factorial
  let P (n : ℕ) := ∃ d : ℕ, d ≡ 1 [MOD m] ∧ (d : ℝ) ∈ Ioo 1 B ∧ d ∣ n
  have hperiodic (n : ℕ) : P (n + period) ↔ P n := by
    refine exists_congr fun d => and_congr_right fun _ => and_congr_right fun hd => ?_
    have hdvd : d ∣ period := Nat.dvd_factorial
      (by exact_mod_cast zero_lt_one.trans hd.1) (Nat.lt_ceil.mpr hd.2).le
    exact (Nat.dvd_add_iff_left hdvd).symm
  have hformula : {n | P n}.HasDensity ((Nat.count P period : ℝ) / period) :=
    hasDensity_of_periodic_count period (Nat.factorial_pos top) P hperiodic
  have hchosen : {n | P n}.HasDensity (δ m α) := by
    simpa only [δ, P, B] using (density_exists m α).choose_spec
  have hδeq : δ m α = (Nat.count P period : ℝ) / period :=
    (tendsto_nhds_unique hformula hchosen).symm
  let D : Finset ℕ := (Finset.range top).filter
    (fun d => d ≡ 1 [MOD m] ∧ (d : ℝ) ∈ Ioo 1 B)
  have hDrepr (d : ℕ) (hd : d ∈ D) : d = ((d - 1) / m) * m + 1 := by
    rcases Finset.mem_filter.mp hd with ⟨_, ⟨hmod, hB⟩⟩
    have h1 : 1 ≤ d := by exact_mod_cast le_of_lt hB.1
    have hdiv : m ∣ d - 1 := (Nat.modEq_iff_dvd' h1).mp hmod.symm
    calc
      d = (d - 1) + 1 := (Nat.sub_add_cancel h1).symm
      _ = ((d - 1) / m) * m + 1 := by rw [Nat.div_mul_cancel hdiv]
  have hDpos (d : ℕ) (hd : d ∈ D) : 0 < d := by
    rcases Finset.mem_filter.mp hd with ⟨_, ⟨_, hB⟩⟩
    exact_mod_cast lt_trans zero_lt_one hB.1
  have hDdvd (d : ℕ) (hd : d ∈ D) : d ∣ period := by
    rcases Finset.mem_filter.mp hd with ⟨_, ⟨_, hB⟩⟩
    exact Nat.dvd_factorial (hDpos d hd) (Nat.lt_ceil.mpr hB.2).le
  have hcount_le : Nat.count P period ≤ ∑ d ∈ D, period / d := by
    rw [Nat.count_eq_card_filter_range]
    calc
      ((Finset.range period).filter P).card ≤
          (D.biUnion fun d => (Finset.range period).filter fun n => d ∣ n).card := by
        apply Finset.card_le_card
        intro n hn
        rcases Finset.mem_filter.mp hn with ⟨hn, ⟨d, hmod, hB, hdvd⟩⟩
        have hd : d ∈ D := Finset.mem_filter.mpr
          ⟨Finset.mem_range.mpr (Nat.lt_ceil.mpr hB.2), ⟨hmod, hB⟩⟩
        exact Finset.mem_biUnion.mpr
          ⟨d, hd, Finset.mem_filter.mpr ⟨hn, hdvd⟩⟩
      _ ≤ ∑ d ∈ D, ((Finset.range period).filter fun n => d ∣ n).card :=
        Finset.card_biUnion_le
      _ = ∑ d ∈ D, period / d := by
        apply Finset.sum_congr rfl
        intro d hd
        calc
          ((Finset.range period).filter fun n => d ∣ n).card =
              ((Finset.range period).filter fun n => n ≡ 0 [MOD d]).card := by
            congr 1
            ext n
            simp [Nat.modEq_zero_iff_dvd]
          _ = Nat.count (fun n : ℕ => n ≡ 0 [MOD d]) period :=
            (Nat.count_eq_card_filter_range (fun n : ℕ => n ≡ 0 [MOD d]) period).symm
          _ = period / d := by
            rw [Nat.count_modEq_card period (hDpos d hd) 0]
            simp [Nat.mod_eq_zero_of_dvd (hDdvd d hd)]
  have hδle : δ m α ≤ ∑ d ∈ D, (1 : ℝ) / d := by
    rw [hδeq]
    have hcountR : (Nat.count P period : ℝ) ≤ (∑ d ∈ D, period / d : ℕ) := by
      exact_mod_cast hcount_le
    calc
      (Nat.count P period : ℝ) / period ≤
          ((∑ d ∈ D, period / d : ℕ) : ℝ) / period :=
        div_le_div_of_nonneg_right hcountR (Nat.cast_nonneg _)
      _ = ∑ d ∈ D, (1 : ℝ) / d := by
        rw [Nat.cast_sum, Finset.sum_div]
        apply Finset.sum_congr rfl
        intro d hd
        rw [Nat.cast_div (hDdvd d hd)]
        have hperiodpos : (period : ℝ) ≠ 0 :=
          (Nat.cast_ne_zero).mpr (Nat.ne_of_gt (Nat.factorial_pos top))
        field_simp [hperiodpos]
        exact (Nat.cast_ne_zero).mpr (Nat.ne_of_gt (hDpos d hd))
  let κ (d : ℕ) := (d - 1) / m
  let K := ⌊B⌋₊
  have hκpos (d : ℕ) (hd : d ∈ D) : 0 < κ d := by
    by_contra h
    have hz : κ d = 0 := by omega
    have hrep := hDrepr d hd
    rcases Finset.mem_filter.mp hd with ⟨_, ⟨_, hB⟩⟩
    have hgt : 1 < d := by exact_mod_cast hB.1
    simp [κ, hz] at hrep
    omega
  have hκle (d : ℕ) (hd : d ∈ D) : κ d ≤ K := by
    rcases Finset.mem_filter.mp hd with ⟨_, ⟨_, hB⟩⟩
    have hrep := hDrepr d hd
    have hm' : 1 ≤ m := by omega
    have hrepR : (d : ℝ) = (κ d : ℝ) * m + 1 := by exact_mod_cast hrep
    have hκnonneg : (0 : ℝ) ≤ (κ d : ℝ) := by positivity
    have hmR : (1 : ℝ) ≤ (m : ℝ) := by exact_mod_cast hm'
    have hκlt : (κ d : ℝ) < (d : ℝ) := by
      nlinarith
    exact Nat.le_floor (le_of_lt (hκlt.trans hB.2))
  have hinj : Set.InjOn κ D := by
    intro a ha b hb hab
    calc
      a = κ a * m + 1 := hDrepr a ha
      _ = κ b * m + 1 := by rw [hab]
      _ = b := (hDrepr b hb).symm
  have hterm (d : ℕ) (hd : d ∈ D) :
      (1 : ℝ) / d < 1 / ((κ d : ℝ) * m) := by
    have hrep : (d : ℝ) = (κ d : ℝ) * m + 1 := by exact_mod_cast hDrepr d hd
    have hκ : 0 < (κ d : ℝ) := by exact_mod_cast hκpos d hd
    have hmR : 0 < (m : ℝ) := by exact_mod_cast hm
    have hdR : 0 < (d : ℝ) := by exact_mod_cast hDpos d hd
    rw [div_lt_div_iff₀ hdR (mul_pos hκ hmR)]
    nlinarith
  have hmap : D.image κ ⊆ Finset.Icc 1 K := by
    intro k hk
    rcases Finset.mem_image.mp hk with ⟨d, hd, rfl⟩
    simp only [Finset.mem_Icc]
    exact ⟨Nat.succ_le_of_lt (hκpos d hd), hκle d hd⟩
  have hsumEq :
      (∑ k ∈ Finset.Icc 1 K, (1 : ℝ) / ((k : ℝ) * m)) = (harmonic K : ℝ) / m := by
    have hh : (harmonic K : ℝ) = ∑ k ∈ Finset.Icc 1 K, (k : ℝ)⁻¹ := by
      rw [harmonic_eq_sum_Icc]
      simp only [Rat.cast_sum, Rat.cast_inv, Rat.cast_natCast]
    calc
      _ = ∑ k ∈ Finset.Icc 1 K, (k : ℝ)⁻¹ * (m : ℝ)⁻¹ := by
        apply Finset.sum_congr rfl
        intro k hk
        simp [one_div, mul_comm]
      _ = (∑ k ∈ Finset.Icc 1 K, (k : ℝ)⁻¹) * (m : ℝ)⁻¹ := by rw [Finset.sum_mul]
      _ = (harmonic K : ℝ) / m := by rw [hh, div_eq_mul_inv]
  have hmap_le :
      (∑ d ∈ D, (1 : ℝ) / ((κ d : ℝ) * m)) ≤ (harmonic K : ℝ) / m := by
    calc
      _ = ∑ k ∈ D.image κ, (1 : ℝ) / ((k : ℝ) * m) := by
        symm
        exact Finset.sum_image hinj
      _ ≤ ∑ k ∈ Finset.Icc 1 K, (1 : ℝ) / ((k : ℝ) * m) := by
        apply Finset.sum_le_sum_of_subset_of_nonneg hmap
        intro k hk hk'
        positivity
      _ = (harmonic K : ℝ) / m := hsumEq
  have hBpos : 1 ≤ B := by
    dsimp [B]
    exact Real.one_le_exp (by positivity)
  have hharm : (harmonic K : ℝ) ≤ 1 + (m : ℝ) ^ α := by
    simpa [K, B, Real.log_exp] using harmonic_floor_le_one_add_log B hBpos
  have hupper : (harmonic K : ℝ) / m ≤ ((m : ℝ) ^ α + 1) / m := by
    calc
      (harmonic K : ℝ) / m ≤ (1 + (m : ℝ) ^ α) / m :=
        div_le_div_of_nonneg_right hharm (by positivity)
      _ = ((m : ℝ) ^ α + 1) / m := by ring
  have hRpos : 0 < ((m : ℝ) ^ α + 1) / m := by positivity
  by_cases hD : D = ∅
  · have hsum0 : (∑ d ∈ D, (1 : ℝ) / d) = 0 := by simp [hD]
    calc
      δ m α ≤ ∑ d ∈ D, (1 : ℝ) / d := hδle
      _ = 0 := hsum0
      _ < ((m : ℝ) ^ α + 1) / m := hRpos
  · have hDne : D.Nonempty := Finset.nonempty_iff_ne_empty.mpr hD
    calc
      δ m α ≤ ∑ d ∈ D, (1 : ℝ) / d := hδle
      _ < (harmonic K : ℝ) / m := by
        exact (Finset.sum_lt_sum_of_nonempty hDne fun d hd => hterm d hd).trans_le hmap_le
      _ ≤ ((m : ℝ) ^ α + 1) / m := hupper

/-- Let $\beta = \frac{1}{\log 2}$. Then $lim_{m\rightarrow\infty} \delta (m, \alpha) = 0$ if
$\alpha < \beta$. This is proved in [Ha92]. -/
@[category research solved, AMS 11]
theorem erdos_697.parts.i {α : ℝ} (hα : α < 1 / log (2 : ℝ)) : Tendsto (δ · α) atTop (𝓝 0) := by
  sorry

/-- $lim_{m\rightarrow\infty} \delta (m, \alpha) = 1$ if $\beta < \alpha$.
This is proved in [Ha92]. -/
@[category research solved, AMS 11]
theorem erdos_697.parts.ii {α : ℝ} (hα : 1 / log (2 : ℝ) < α) : Tendsto (δ · α) atTop (𝓝 1) := by
  sorry

end Erdos697
