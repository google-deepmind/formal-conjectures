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

/-- For each $m$ and $\alpha$, the density of the set of integers which are divisible by
some $d \equiv 1 \pmod{m}$ with $1 < d < \exp (m ^ \alpha)$ exists. -/
@[category research solved, AMS 11]
theorem density_exists (m : ℕ) (α : ℝ) : ∃ δ, HasDensity
    {n : ℕ | ∃ d, d ≡ 1 [MOD m] ∧ (d : ℝ) ∈ Set.Ioo 1 (exp (m ^ α)) ∧ d ∣ n} δ := by
  classical
  let B := exp ((m : ℝ) ^ α)
  let period := (⌈B⌉₊).factorial
  let P (n : ℕ) := ∃ d : ℕ, d ≡ 1 [MOD m] ∧ (d : ℝ) ∈ Ioo 1 B ∧ d ∣ n
  have hperiodic (n : ℕ) : P (n + period) ↔ P n := by
    refine exists_congr fun d => and_congr_right fun _ => and_congr_right fun hd => ?_
    have hdvd : d ∣ period := Nat.dvd_factorial
      (by exact_mod_cast zero_lt_one.trans hd.1) (Nat.lt_ceil.mpr hd.2).le
    exact (Nat.dvd_add_iff_left hdvd).symm
  exact ⟨_, Nat.hasDensity_of_periodic (Nat.factorial_pos _) hperiodic⟩

/-- For each $m$ and $\alpha$, $\delta (m, \alpha)$ is the density of the set of integers which are
divisible by some $d \equiv 1 \pmod{m}$ with $1 < d < exp (m ^ \alpha)$.

The density exists by `density_exists`. It is chosen with `Classical.epsilon` rather than from
the proof of `density_exists`, so that statements about `δ` do not depend on that proof. -/
noncomputable def δ (m : ℕ) (α : ℝ) : ℝ :=
  Classical.epsilon fun δ ↦ HasDensity
    {n : ℕ | ∃ d, d ≡ 1 [MOD m] ∧ (d : ℝ) ∈ Set.Ioo 1 (exp (m ^ α)) ∧ d ∣ n} δ

/-- `δ m α` is the density of the set in `density_exists`. -/
@[category API, AMS 11]
theorem hasDensity_δ (m : ℕ) (α : ℝ) : HasDensity
    {n : ℕ | ∃ d, d ≡ 1 [MOD m] ∧ (d : ℝ) ∈ Set.Ioo 1 (exp (m ^ α)) ∧ d ∣ n} (δ m α) :=
  Classical.epsilon_spec (density_exists m α)

/-- $\delta < \frac{m ^ \alpha + 1}{m}$. This shows that
$lim_{m\rightarrow\infty} \delta (m, \alpha) = 0$ for $\alpha < 1$.
At $m = 0$, both sides are 0, so the strict bound requires $m > 0$.
-/

@[category research solved, AMS 11]
theorem erdos_697.variants.delta_lt (m : ℕ) (α : ℝ) (hm : 0 < m) : δ m α < (m ^ α + 1) / m := by
  classical
  let B := exp ((m : ℝ) ^ α)
  let top := ⌈B⌉₊
  let D : Finset ℕ := (Finset.range top).filter
    (fun d => d ≡ 1 [MOD m] ∧ (d : ℝ) ∈ Ioo 1 B)
  have hDmem : ∀ d ∈ D, d ≡ 1 [MOD m] ∧ (d : ℝ) ∈ Ioo 1 B :=
    fun d hd => (Finset.mem_filter.mp hd).2
  have hDpos : ∀ d ∈ D, 0 < d := by
    intro d hd
    exact_mod_cast lt_trans zero_lt_one (hDmem d hd).2.1
  have hset : {n : ℕ | ∃ d : ℕ, d ≡ 1 [MOD m] ∧ (d : ℝ) ∈ Ioo 1 B ∧ d ∣ n} =
      {n : ℕ | ∃ d ∈ D, d ∣ n} := by
    ext n
    constructor
    · rintro ⟨d, hmod, hB, hdvd⟩
      exact ⟨d, Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (Nat.lt_ceil.mpr hB.2), hmod, hB⟩, hdvd⟩
    · rintro ⟨d, hd, hdvd⟩
      exact ⟨d, (hDmem d hd).1, (hDmem d hd).2, hdvd⟩
  have hδle : δ m α ≤ ∑ d ∈ D, (1 : ℝ) / d := by
    apply Nat.hasDensity_le_sum_inv_div hDpos
    simpa only [hset, B] using hasDensity_δ m α
  have hB1 : 1 ≤ B := Real.one_le_exp (by positivity)
  by_cases hD : D = ∅
  · have hsum0 : (∑ d ∈ D, (1 : ℝ) / d) = 0 := by simp [hD]
    calc
      δ m α ≤ ∑ d ∈ D, (1 : ℝ) / d := hδle
      _ = 0 := hsum0
      _ < ((m : ℝ) ^ α + 1) / m := by positivity
  · have hDne : D.Nonempty := Finset.nonempty_iff_ne_empty.mpr hD
    have hκle : ∀ d ∈ D, (d - 1) / m ≤ ⌊B⌋₊ := by
      intro d hd
      have hdB : (d : ℝ) < B := (hDmem d hd).2.2
      have hle : (((d - 1) / m : ℕ) : ℝ) ≤ (d : ℝ) := by
        exact_mod_cast (Nat.div_le_self (d - 1) m).trans (Nat.sub_le d 1)
      exact Nat.le_floor (hle.trans hdB.le)
    have hsumlt := Nat.sum_inv_lt_harmonic_div hm hDne
      (fun d hd => (hDmem d hd).1)
      (fun d hd => by exact_mod_cast (hDmem d hd).2.1) hκle
    have hharm : (harmonic ⌊B⌋₊ : ℝ) ≤ 1 + (m : ℝ) ^ α := by
      simpa [B, Real.log_exp] using harmonic_floor_le_one_add_log B hB1
    calc
      δ m α ≤ ∑ d ∈ D, (1 : ℝ) / d := hδle
      _ < (harmonic ⌊B⌋₊ : ℝ) / m := hsumlt
      _ ≤ (1 + (m : ℝ) ^ α) / m :=
        div_le_div_of_nonneg_right hharm (by positivity)
      _ = ((m : ℝ) ^ α + 1) / m := by ring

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
