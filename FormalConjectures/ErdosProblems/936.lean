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
# Erdős Problem 936

*Reference:* [erdosproblems.com/936](https://www.erdosproblems.com/936)
-/

@[expose] public section

open Filter Nat

namespace Erdos936

/--
The predicate that `a n` is only powerful for finitely many `n`.
-/
def EventuallyNotPowerful (a : ℕ → ℕ) : Prop := atTop.Eventually (fun n => ¬ (a n).Powerful)

/-- Is $2^n + 1$ powerful for finitely many $n$? -/
@[category research open, question, AMS 11]
theorem erdos_936.variants.two_pow_add_one :
   EventuallyNotPowerful (2 ^ · + 1) := by
  sorry

/-- Is $2^n - 1$ powerful for finitely many $n$? -/
@[category research open, question, AMS 11]
theorem erdos_936.variants.two_pow_sub_one :
   EventuallyNotPowerful (2 ^ · - 1) := by
  sorry

/-- Is $n! + 1$ powerful for finitely many $n$? -/
@[category research open, question, AMS 11]
theorem erdos_936.variants.factorial_add_one :
   EventuallyNotPowerful (·! + 1) := by
  sorry

/-- Is $n! - 1$ powerful for finitely many $n$? -/
@[category research open, question, AMS 11]
theorem erdos_936.variants.factorial_sub_one :
   EventuallyNotPowerful (·! - 1) := by
  sorry

/--
Assuming the *abc* conjecture (`ABC.abc.variants.lt_constant_mul`), $2^n + 1$ is powerful for
only finitely many $n$.
-/
@[category research solved, AMS 11]
theorem erdos_936.variants.two_pow_add_one_of_abc
    (habc : ∀ ε : ℝ, 0 < ε → ∃ K : ℝ, ∀ (a b c : ℕ), 0 < a → 0 < b → 0 < c →
      ({a, b, c} : Set ℕ).Pairwise Nat.Coprime → a + b = c →
      (c : ℝ) < K * (((a * b * c).primeFactors.prod id : ℕ) : ℝ) ^ (1 + ε)) :
    EventuallyNotPowerful (2 ^ · + 1) := by
  have hprod_dvd : ∀ {s : Finset ℕ} {f : ℕ → ℕ} {m : ℕ},
      (s : Set ℕ).Pairwise (fun x y => Nat.Coprime (f x) (f y)) →
      (∀ x ∈ s, f x ∣ m) → (∏ x ∈ s, f x) ∣ m := by
    intro s f m hcop hdvd
    classical
    induction s using Finset.induction_on with
    | empty => simp
    | @insert a s ha ih =>
      rw [Finset.prod_insert ha]
      have hcop_a : Nat.Coprime (f a) (∏ x ∈ s, f x) :=
        Nat.Coprime.prod_right fun x hx =>
          hcop (Finset.mem_insert_self a s) (Finset.mem_insert_of_mem hx) (fun h => ha (h ▸ hx))
      exact hcop_a.mul_dvd_of_dvd_of_dvd (hdvd a (Finset.mem_insert_self a s))
        (ih (hcop.mono (by simp)) (fun x hx => hdvd x (Finset.mem_insert_of_mem hx)))
  have hrad_pow : ∀ {m : ℕ}, 0 < m → m.Powerful →
      ((m.primeFactors.prod id : ℕ) : ℝ) ≤ (m : ℝ) ^ (1 / 2 : ℝ) := by
    intro m hm hpow
    have hdvd : (m.primeFactors.prod id) ^ 2 ∣ m := by
      rw [← Finset.prod_pow]
      refine hprod_dvd (fun p hp q hq hpq => ?_) (fun p hp => hpow p hp)
      exact ((Nat.coprime_primes (Nat.prime_of_mem_primeFactors hp)
        (Nat.prime_of_mem_primeFactors hq)).mpr hpq).pow 2 2
    have hsq : ((m.primeFactors.prod id : ℕ) : ℝ) ^ 2 ≤ (m : ℝ) := by
      exact_mod_cast Nat.le_of_dvd hm hdvd
    calc
      ((m.primeFactors.prod id : ℕ) : ℝ) = (((m.primeFactors.prod id : ℕ) : ℝ) ^ 2) ^ (1 / 2 : ℝ) := by
        rw [← Real.rpow_natCast _ 2, ← Real.rpow_mul (Nat.cast_nonneg _)]; norm_num
      _ ≤ (m : ℝ) ^ (1 / 2 : ℝ) := Real.rpow_le_rpow (sq_nonneg _) hsq (by norm_num)
  obtain ⟨K, hK⟩ := habc (1 / 2 : ℝ) (by norm_num)
  let K' : ℝ := max K 1
  have hK'pos : 0 < K' := lt_of_lt_of_le zero_lt_one (le_max_right K 1)
  let C : ℝ := K' * (2 : ℝ) ^ (3 / 2 : ℝ)
  obtain ⟨N, hN⟩ := exists_nat_gt (C ^ 4)
  rw [EventuallyNotPowerful, Filter.eventually_atTop]
  refine ⟨max N 1, fun n hn hpow => ?_⟩
  have hn1 : 1 ≤ n := le_trans (le_max_right N 1) hn
  have hNle : N ≤ n := le_trans (le_max_left N 1) hn
  have hcpos : 0 < 2 ^ n + 1 := Nat.succ_pos _
  have hcop : Nat.Coprime (2 ^ n) (2 ^ n + 1) := by simp [add_comm]
  have hpw : ({1, 2 ^ n, 2 ^ n + 1} : Set ℕ).Pairwise Nat.Coprime := by
    intro x hx y hy hxy
    simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hx hy
    rcases hx with rfl | rfl | rfl <;> rcases hy with rfl | rfl | rfl
    · exact absurd rfl hxy
    · exact Nat.coprime_one_left _
    · exact Nat.coprime_one_left _
    · exact Nat.coprime_one_right _
    · exact absurd rfl hxy
    · exact hcop
    · exact Nat.coprime_one_right _
    · exact hcop.symm
    · exact absurd rfl hxy
  have hlt0 := hK 1 (2 ^ n) (2 ^ n + 1) Nat.one_pos (by positivity) hcpos hpw (by omega)
  have hrad_nat : (1 * 2 ^ n * (2 ^ n + 1)).primeFactors.prod id ≤
      2 * (2 ^ n + 1).primeFactors.prod id := by
    rw [one_mul, Nat.primeFactors_mul (by positivity) (by omega)]
    have h1 : 1 ≤ ∏ p ∈ (2 ^ n).primeFactors ∩ (2 ^ n + 1).primeFactors, id p :=
      Finset.one_le_prod fun p hp =>
        (Nat.prime_of_mem_primeFactors (Finset.mem_inter.mp hp).1).one_le
    have h2 : (2 ^ n).primeFactors.prod id = 2 := by
      rw [Nat.primeFactors_pow 2 (by omega), Nat.Prime.primeFactors Nat.prime_two]; simp
    calc
      ∏ p ∈ (2 ^ n).primeFactors ∪ (2 ^ n + 1).primeFactors, id p
          ≤ (∏ p ∈ (2 ^ n).primeFactors ∪ (2 ^ n + 1).primeFactors, id p) *
              (∏ p ∈ (2 ^ n).primeFactors ∩ (2 ^ n + 1).primeFactors, id p) :=
        Nat.le_mul_of_pos_right _ h1
      _ = (2 ^ n).primeFactors.prod id * (2 ^ n + 1).primeFactors.prod id :=
        Finset.prod_union_inter
      _ = 2 * (2 ^ n + 1).primeFactors.prod id := by rw [h2]
  have hrad_real : (((1 * 2 ^ n * (2 ^ n + 1)).primeFactors.prod id : ℕ) : ℝ) ≤
      2 * ((2 ^ n + 1 : ℕ) : ℝ) ^ (1 / 2 : ℝ) := by
    calc
      (((1 * 2 ^ n * (2 ^ n + 1)).primeFactors.prod id : ℕ) : ℝ)
          ≤ ((2 * (2 ^ n + 1).primeFactors.prod id : ℕ) : ℝ) := by exact_mod_cast hrad_nat
      _ = 2 * (((2 ^ n + 1).primeFactors.prod id : ℕ) : ℝ) := by push_cast; rfl
      _ ≤ 2 * ((2 ^ n + 1 : ℕ) : ℝ) ^ (1 / 2 : ℝ) := by gcongr; exact hrad_pow hcpos hpow
  have hc_real : (0 : ℝ) < ((2 ^ n + 1 : ℕ) : ℝ) := Nat.cast_pos.mpr hcpos
  have hltC : ((2 ^ n + 1 : ℕ) : ℝ) < C * ((2 ^ n + 1 : ℕ) : ℝ) ^ (3 / 4 : ℝ) := by
    have h1 : ((2 ^ n + 1 : ℕ) : ℝ) <
        K * (((1 * 2 ^ n * (2 ^ n + 1)).primeFactors.prod id : ℕ) : ℝ) ^ (3 / 2 : ℝ) := by
      have : (1 : ℝ) + 1 / 2 = 3 / 2 := by norm_num
      rwa [this] at hlt0
    have hrnn : (0 : ℝ) ≤ ((1 * 2 ^ n * (2 ^ n + 1)).primeFactors.prod id : ℕ) := Nat.cast_nonneg _
    have h2 : K * (((1 * 2 ^ n * (2 ^ n + 1)).primeFactors.prod id : ℕ) : ℝ) ^ (3 / 2 : ℝ) ≤
        K' * (2 * ((2 ^ n + 1 : ℕ) : ℝ) ^ (1 / 2 : ℝ)) ^ (3 / 2 : ℝ) :=
      le_trans (mul_le_mul_of_nonneg_right (le_max_left K 1) (Real.rpow_nonneg hrnn _))
        (mul_le_mul_of_nonneg_left (Real.rpow_le_rpow hrnn hrad_real (by norm_num)) hK'pos.le)
    have h3 : K' * (2 * ((2 ^ n + 1 : ℕ) : ℝ) ^ (1 / 2 : ℝ)) ^ (3 / 2 : ℝ) =
        C * ((2 ^ n + 1 : ℕ) : ℝ) ^ (3 / 4 : ℝ) := by
      rw [Real.mul_rpow (by norm_num) (Real.rpow_nonneg hc_real.le _),
        ← Real.rpow_mul hc_real.le]
      have : (1 / 2 : ℝ) * (3 / 2 : ℝ) = 3 / 4 := by norm_num
      rw [this]; dsimp only [C]; ring
    linarith [h1, h2, h3]
  have hq : ((2 ^ n + 1 : ℕ) : ℝ) ^ (1 / 4 : ℝ) < C := by
    have hm : ((2 ^ n + 1 : ℕ) : ℝ) ^ (1 / 4 : ℝ) * ((2 ^ n + 1 : ℕ) : ℝ) ^ (3 / 4 : ℝ) <
        C * ((2 ^ n + 1 : ℕ) : ℝ) ^ (3 / 4 : ℝ) := by
      rw [← Real.rpow_add hc_real, show (1 / 4 : ℝ) + 3 / 4 = 1 by norm_num, Real.rpow_one]
      exact hltC
    exact lt_of_mul_lt_mul_right hm (Real.rpow_pos_of_pos hc_real _).le
  have hltC4 : ((2 ^ n + 1 : ℕ) : ℝ) < C ^ 4 := by
    have h4 := pow_lt_pow_left₀ hq (Real.rpow_pos_of_pos hc_real _).le (by norm_num : 4 ≠ 0)
    have hpow4 : (((2 ^ n + 1 : ℕ) : ℝ) ^ (1 / 4 : ℝ)) ^ (4 : ℕ) = ((2 ^ n + 1 : ℕ) : ℝ) := by
      rw [← Real.rpow_natCast _ 4, ← Real.rpow_mul hc_real.le]; norm_num
    rwa [hpow4] at h4
  have hbig : (N : ℝ) ≤ ((2 ^ n + 1 : ℕ) : ℝ) := by
    exact_mod_cast le_of_lt (calc N ≤ n := hNle
      _ < 2 ^ n := Nat.lt_two_pow_self
      _ ≤ 2 ^ n + 1 := Nat.le_succ _)
  linarith

/--
Assuming the *abc* conjecture (`ABC.abc.variants.lt_constant_mul`), $2^n - 1$ is powerful for
only finitely many $n$.
-/
@[category research solved, AMS 11]
theorem erdos_936.variants.two_pow_sub_one_of_abc
    (habc : ∀ ε : ℝ, 0 < ε → ∃ K : ℝ, ∀ (a b c : ℕ), 0 < a → 0 < b → 0 < c →
      ({a, b, c} : Set ℕ).Pairwise Nat.Coprime → a + b = c →
      (c : ℝ) < K * (((a * b * c).primeFactors.prod id : ℕ) : ℝ) ^ (1 + ε)) :
    EventuallyNotPowerful (2 ^ · - 1) := by
  have hprod_dvd : ∀ {s : Finset ℕ} {f : ℕ → ℕ} {m : ℕ},
      (s : Set ℕ).Pairwise (fun x y => Nat.Coprime (f x) (f y)) →
      (∀ x ∈ s, f x ∣ m) → (∏ x ∈ s, f x) ∣ m := by
    intro s f m hcop hdvd
    classical
    induction s using Finset.induction_on with
    | empty => simp
    | @insert a s ha ih =>
      rw [Finset.prod_insert ha]
      have hcop_a : Nat.Coprime (f a) (∏ x ∈ s, f x) :=
        Nat.Coprime.prod_right fun x hx =>
          hcop (Finset.mem_insert_self a s) (Finset.mem_insert_of_mem hx) (fun h => ha (h ▸ hx))
      exact hcop_a.mul_dvd_of_dvd_of_dvd (hdvd a (Finset.mem_insert_self a s))
        (ih (hcop.mono (by simp)) (fun x hx => hdvd x (Finset.mem_insert_of_mem hx)))
  have hrad_pow : ∀ {m : ℕ}, 0 < m → m.Powerful →
      ((m.primeFactors.prod id : ℕ) : ℝ) ≤ (m : ℝ) ^ (1 / 2 : ℝ) := by
    intro m hm hpow
    have hdvd : (m.primeFactors.prod id) ^ 2 ∣ m := by
      rw [← Finset.prod_pow]
      refine hprod_dvd (fun p hp q hq hpq => ?_) (fun p hp => hpow p hp)
      exact ((Nat.coprime_primes (Nat.prime_of_mem_primeFactors hp)
        (Nat.prime_of_mem_primeFactors hq)).mpr hpq).pow 2 2
    have hsq : ((m.primeFactors.prod id : ℕ) : ℝ) ^ 2 ≤ (m : ℝ) := by
      exact_mod_cast Nat.le_of_dvd hm hdvd
    calc
      ((m.primeFactors.prod id : ℕ) : ℝ) = (((m.primeFactors.prod id : ℕ) : ℝ) ^ 2) ^ (1 / 2 : ℝ) := by
        rw [← Real.rpow_natCast _ 2, ← Real.rpow_mul (Nat.cast_nonneg _)]; norm_num
      _ ≤ (m : ℝ) ^ (1 / 2 : ℝ) := Real.rpow_le_rpow (sq_nonneg _) hsq (by norm_num)
  obtain ⟨K, hK⟩ := habc (1 / 2 : ℝ) (by norm_num)
  let K' : ℝ := max K 1
  have hK'pos : 0 < K' := lt_of_lt_of_le zero_lt_one (le_max_right K 1)
  let C : ℝ := K' * (2 : ℝ) ^ (3 / 2 : ℝ)
  obtain ⟨N, hN⟩ := exists_nat_gt (C ^ 4)
  rw [EventuallyNotPowerful, Filter.eventually_atTop]
  refine ⟨max N 2, fun n hn hpow => ?_⟩
  have hn2 : 2 ≤ n := le_trans (le_max_right N 2) hn
  have hNle : N ≤ n := le_trans (le_max_left N 2) hn
  have h2ge4 : 4 ≤ 2 ^ n := le_trans (by norm_num : 4 ≤ 2 ^ 2) (Nat.pow_le_pow_right (by omega) hn2)
  have hbpos : 0 < 2 ^ n - 1 := by omega
  have hcpos : 0 < 2 ^ n := by omega
  have hcop : Nat.Coprime (2 ^ n - 1) (2 ^ n) := by
    have hadd : (2 ^ n - 1) + 1 = 2 ^ n := by omega
    rw [← hadd]; exact Nat.coprime_self_add_right.mpr (Nat.coprime_one_right _)
  have hpw : ({1, 2 ^ n - 1, 2 ^ n} : Set ℕ).Pairwise Nat.Coprime := by
    intro x hx y hy hxy
    simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hx hy
    rcases hx with rfl | rfl | rfl <;> rcases hy with rfl | rfl | rfl
    · exact absurd rfl hxy
    · exact Nat.coprime_one_left _
    · exact Nat.coprime_one_left _
    · exact Nat.coprime_one_right _
    · exact absurd rfl hxy
    · exact hcop
    · exact Nat.coprime_one_right _
    · exact hcop.symm
    · exact absurd rfl hxy
  have hlt0 := hK 1 (2 ^ n - 1) (2 ^ n) Nat.one_pos hbpos hcpos hpw (by omega)
  have hrad_nat : (1 * (2 ^ n - 1) * 2 ^ n).primeFactors.prod id ≤
      2 * (2 ^ n - 1).primeFactors.prod id := by
    rw [one_mul, mul_comm, Nat.primeFactors_mul (by omega) (by omega)]
    have h1 : 1 ≤ ∏ p ∈ (2 ^ n).primeFactors ∩ (2 ^ n - 1).primeFactors, id p :=
      Finset.one_le_prod fun p hp =>
        (Nat.prime_of_mem_primeFactors (Finset.mem_inter.mp hp).1).one_le
    have h2 : (2 ^ n).primeFactors.prod id = 2 := by
      rw [Nat.primeFactors_pow 2 (by omega), Nat.Prime.primeFactors Nat.prime_two]; simp
    calc
      ∏ p ∈ (2 ^ n).primeFactors ∪ (2 ^ n - 1).primeFactors, id p
          ≤ (∏ p ∈ (2 ^ n).primeFactors ∪ (2 ^ n - 1).primeFactors, id p) *
              (∏ p ∈ (2 ^ n).primeFactors ∩ (2 ^ n - 1).primeFactors, id p) :=
        Nat.le_mul_of_pos_right _ h1
      _ = (2 ^ n).primeFactors.prod id * (2 ^ n - 1).primeFactors.prod id :=
        Finset.prod_union_inter
      _ = 2 * (2 ^ n - 1).primeFactors.prod id := by rw [h2]
  have hrad_real : (((1 * (2 ^ n - 1) * 2 ^ n).primeFactors.prod id : ℕ) : ℝ) ≤
      2 * ((2 ^ n : ℕ) : ℝ) ^ (1 / 2 : ℝ) := by
    have hle_c : ((2 ^ n - 1 : ℕ) : ℝ) ≤ ((2 ^ n : ℕ) : ℝ) := by
      exact_mod_cast Nat.sub_le (2 ^ n) 1
    calc
      (((1 * (2 ^ n - 1) * 2 ^ n).primeFactors.prod id : ℕ) : ℝ)
          ≤ ((2 * (2 ^ n - 1).primeFactors.prod id : ℕ) : ℝ) := by exact_mod_cast hrad_nat
      _ = 2 * (((2 ^ n - 1).primeFactors.prod id : ℕ) : ℝ) := by push_cast; rfl
      _ ≤ 2 * ((2 ^ n - 1 : ℕ) : ℝ) ^ (1 / 2 : ℝ) := by gcongr; exact hrad_pow hbpos hpow
      _ ≤ 2 * ((2 ^ n : ℕ) : ℝ) ^ (1 / 2 : ℝ) := by gcongr
  have hc_real : (0 : ℝ) < ((2 ^ n : ℕ) : ℝ) := Nat.cast_pos.mpr hcpos
  have hltC : ((2 ^ n : ℕ) : ℝ) < C * ((2 ^ n : ℕ) : ℝ) ^ (3 / 4 : ℝ) := by
    have h1 : ((2 ^ n : ℕ) : ℝ) <
        K * (((1 * (2 ^ n - 1) * 2 ^ n).primeFactors.prod id : ℕ) : ℝ) ^ (3 / 2 : ℝ) := by
      have : (1 : ℝ) + 1 / 2 = 3 / 2 := by norm_num
      rwa [this] at hlt0
    have hrnn : (0 : ℝ) ≤ ((1 * (2 ^ n - 1) * 2 ^ n).primeFactors.prod id : ℕ) := Nat.cast_nonneg _
    have h2 : K * (((1 * (2 ^ n - 1) * 2 ^ n).primeFactors.prod id : ℕ) : ℝ) ^ (3 / 2 : ℝ) ≤
        K' * (2 * ((2 ^ n : ℕ) : ℝ) ^ (1 / 2 : ℝ)) ^ (3 / 2 : ℝ) :=
      le_trans (mul_le_mul_of_nonneg_right (le_max_left K 1) (Real.rpow_nonneg hrnn _))
        (mul_le_mul_of_nonneg_left (Real.rpow_le_rpow hrnn hrad_real (by norm_num)) hK'pos.le)
    have h3 : K' * (2 * ((2 ^ n : ℕ) : ℝ) ^ (1 / 2 : ℝ)) ^ (3 / 2 : ℝ) =
        C * ((2 ^ n : ℕ) : ℝ) ^ (3 / 4 : ℝ) := by
      rw [Real.mul_rpow (by norm_num) (Real.rpow_nonneg hc_real.le _),
        ← Real.rpow_mul hc_real.le]
      have : (1 / 2 : ℝ) * (3 / 2 : ℝ) = 3 / 4 := by norm_num
      rw [this]; dsimp only [C]; ring
    linarith [h1, h2, h3]
  have hq : ((2 ^ n : ℕ) : ℝ) ^ (1 / 4 : ℝ) < C := by
    have hm : ((2 ^ n : ℕ) : ℝ) ^ (1 / 4 : ℝ) * ((2 ^ n : ℕ) : ℝ) ^ (3 / 4 : ℝ) <
        C * ((2 ^ n : ℕ) : ℝ) ^ (3 / 4 : ℝ) := by
      rw [← Real.rpow_add hc_real, show (1 / 4 : ℝ) + 3 / 4 = 1 by norm_num, Real.rpow_one]
      exact hltC
    exact lt_of_mul_lt_mul_right hm (Real.rpow_pos_of_pos hc_real _).le
  have hltC4 : ((2 ^ n : ℕ) : ℝ) < C ^ 4 := by
    have h4 := pow_lt_pow_left₀ hq (Real.rpow_pos_of_pos hc_real _).le (by norm_num : 4 ≠ 0)
    have hpow4 : (((2 ^ n : ℕ) : ℝ) ^ (1 / 4 : ℝ)) ^ (4 : ℕ) = ((2 ^ n : ℕ) : ℝ) := by
      rw [← Real.rpow_natCast _ 4, ← Real.rpow_mul hc_real.le]; norm_num
    rwa [hpow4] at h4
  have hbig : (N : ℝ) ≤ ((2 ^ n : ℕ) : ℝ) := by
    exact_mod_cast le_trans hNle (le_of_lt Nat.lt_two_pow_self)
  linarith

end Erdos936
