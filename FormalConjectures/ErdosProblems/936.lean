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

private lemma radical_factorial_le (n : ℕ) :
    UniqueFactorizationMonoid.radical n.factorial ≤ 4 ^ n := by
  refine le_trans (le_of_eq ?_) (primorial_le_four_pow n)
  rw [Nat.radical_eq_prod_primeFactors, primorial]
  apply Finset.prod_congr _ (fun _ _ => rfl)
  ext p
  rw [Nat.mem_primeFactors, Finset.mem_filter, Finset.mem_range, Nat.lt_succ_iff]
  exact ⟨fun h => ⟨h.1.dvd_factorial.mp h.2.1, h.1⟩,
    fun h => ⟨h.2, h.2.dvd_factorial.mpr h.1, Nat.factorial_ne_zero _⟩⟩

private lemma radical_sq_le {n : ℕ} (hn : 0 < n) (hp : n.Powerful) :
    UniqueFactorizationMonoid.radical n ^ 2 ≤ n := by
  rw [Nat.radical_eq_prod_primeFactors, ← Finset.prod_pow]
  refine le_trans ?_ (Nat.prod_primeFactors_pow_factorization hn.ne').symm.le
  apply Finset.prod_le_prod
  intro p h
  exact Nat.pow_le_pow_right (Nat.pos_of_mem_primeFactors h)
    (((Nat.prime_of_mem_primeFactors h).pow_dvd_iff_le_factorization hn.ne').mp (hp p h))

private lemma pairwise_coprime_add_one {a c : ℕ} (hac : a + 1 = c) :
    ({a, 1, c} : Set ℕ).Pairwise Nat.Coprime := by
  have hac_cop : a.Coprime c := by
    rw [← hac]
    exact Nat.coprime_self_add_right.mpr (Nat.coprime_one_right a)
  intro x hx y hy hxy
  simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hx hy
  rcases hx with rfl | rfl | rfl <;> rcases hy with rfl | rfl | rfl
  · exact absurd rfl hxy
  · exact Nat.coprime_one_right a
  · exact hac_cop
  · exact Nat.coprime_one_left a
  · exact absurd rfl hxy
  · exact Nat.coprime_one_left c
  · exact hac_cop.symm
  · exact Nat.coprime_one_right c
  · exact absurd rfl hxy

private lemma neighbor_bound_of_abc
    (habc : ∀ ε : ℝ, 0 < ε → ∃ K : ℝ, ∀ (a b c : ℕ), 0 < a → 0 < b → 0 < c →
      ({a, b, c} : Set ℕ).Pairwise Nat.Coprime → a + b = c →
      (c : ℝ) < K * (((a * b * c).primeFactors.prod id : ℕ) : ℝ) ^ (1 + ε)) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ x y : ℕ, 0 < x → 0 < y → (x + 1 = y ∨ y + 1 = x) →
      y.Powerful → (x : ℝ) ≤ C * ((UniqueFactorizationMonoid.radical x : ℕ) : ℝ) ^ 4 := by
  obtain ⟨K, hK⟩ := habc (1 / 3) (by norm_num)
  refine ⟨|K| ^ 3, by positivity, ?_⟩
  intro x y hx hy hxy hp
  let c := max x y
  have hc_pos : 0 < c := by unfold c; omega
  have hac : min x y + 1 = c := by unfold c; omega
  have prod : min x y * 1 * c = x * y := by
    rw [mul_one]
    exact min_mul_max x y
  have h := le_of_lt (hK (min x y) 1 c (by omega) one_pos hc_pos
    (pairwise_coprime_add_one hac) hac)
  rw [prod, ← Nat.radical_eq_prod_primeFactors] at h
  let R : ℝ := (UniqueFactorizationMonoid.radical (x * y) : ℕ)
  have hR : 0 ≤ R := by unfold R; positivity
  have h' : (c : ℝ) ≤ |K| * R ^ (1 + 1 / 3 : ℝ) :=
    h.trans (mul_le_mul_of_nonneg_right (le_abs_self _) (by positivity))
  have hpow : (R ^ (1 + 1 / 3 : ℝ)) ^ 3 = R ^ 4 := by
    rw [← Real.rpow_mul_natCast hR, show (1 + 1 / 3 : ℝ) * ↑(3 : ℕ) = ↑(4 : ℕ) by norm_num,
      Real.rpow_natCast]
  have hr : R ≤ ((UniqueFactorizationMonoid.radical x : ℕ) : ℝ) *
      ((UniqueFactorizationMonoid.radical y : ℕ) : ℝ) := by
    unfold R
    exact_mod_cast Nat.le_of_dvd
      (mul_pos (Nat.radical_pos x) (Nat.radical_pos y)) UniqueFactorizationMonoid.radical_mul_dvd
  have hyc : ((UniqueFactorizationMonoid.radical y : ℕ) : ℝ) ^ 2 ≤ c := by
    exact_mod_cast (radical_sq_le hy hp).trans (le_max_right x y)
  have bound : (c : ℝ) ≤ |K| ^ 3 * ((UniqueFactorizationMonoid.radical x : ℕ) : ℝ) ^ 4 := by
    apply le_of_mul_le_mul_right _ (show 0 < (c : ℝ) ^ 2 by positivity)
    calc
      (c : ℝ) * c ^ 2 = (c : ℝ) ^ 3 := by ring
      _ ≤ (|K| * R ^ (1 + 1 / 3 : ℝ)) ^ 3 := by gcongr
      _ = |K| ^ 3 * R ^ 4 := by rw [mul_pow, hpow]
      _ ≤ |K| ^ 3 * (((UniqueFactorizationMonoid.radical x : ℕ) : ℝ) *
            ((UniqueFactorizationMonoid.radical y : ℕ) : ℝ)) ^ 4 := by gcongr
      _ = |K| ^ 3 * ((UniqueFactorizationMonoid.radical x : ℕ) : ℝ) ^ 4 *
            (((UniqueFactorizationMonoid.radical y : ℕ) : ℝ) ^ 2) ^ 2 := by ring
      _ ≤ _ := by gcongr
  exact le_trans (by exact_mod_cast le_max_left x y) bound

private lemma eventually_not_powerful_both_of_abc {f : ℕ → ℕ}
    (habc : ∀ ε : ℝ, 0 < ε → ∃ K : ℝ, ∀ (a b c : ℕ), 0 < a → 0 < b → 0 < c →
      ({a, b, c} : Set ℕ).Pairwise Nat.Coprime → a + b = c →
      (c : ℝ) < K * (((a * b * c).primeFactors.prod id : ℕ) : ℝ) ^ (1 + ε))
    (large : ∀ C : ℝ, 0 ≤ C →
      ∀ᶠ n in atTop, C * ((UniqueFactorizationMonoid.radical (f n) : ℕ) : ℝ) ^ 4 < f n) :
    EventuallyNotPowerful (fun n => f n + 1) ∧ EventuallyNotPowerful (fun n => f n - 1) := by
  obtain ⟨C, hC, bound⟩ := neighbor_bound_of_abc habc
  have h : ∀ᶠ n in atTop, ¬ (f n + 1).Powerful ∧ ¬ (f n - 1).Powerful := by
    filter_upwards [large C hC, large 1 zero_le_one] with n hn hn'
    have hpos : (1 : ℝ) ≤ UniqueFactorizationMonoid.radical (f n) := by
      exact_mod_cast Nat.radical_pos _
    have hx : 1 < f n := by
      rw [one_mul] at hn'
      exact_mod_cast lt_of_le_of_lt (one_le_pow₀ hpos) hn'
    exact ⟨fun hp => hn.not_ge (bound _ _ (by omega) (by omega) (.inl rfl) hp),
      fun hp => hn.not_ge (bound _ _ (by omega) (by omega) (.inr (by omega)) hp)⟩
  exact eventually_and.mp h

private lemma factorials_of_abc
    (habc : ∀ ε : ℝ, 0 < ε → ∃ K : ℝ, ∀ (a b c : ℕ), 0 < a → 0 < b → 0 < c →
      ({a, b, c} : Set ℕ).Pairwise Nat.Coprime → a + b = c →
      (c : ℝ) < K * (((a * b * c).primeFactors.prod id : ℕ) : ℝ) ^ (1 + ε)) :
    EventuallyNotPowerful (·! + 1) ∧ EventuallyNotPowerful (·! - 1) := by
  refine eventually_not_powerful_both_of_abc (f := Nat.factorial) habc ?_
  intro C hC
  have lim := (FloorSemiring.tendsto_pow_div_factorial_atTop ((4 : ℝ) ^ 4)).const_mul C
  filter_upwards [lim.eventually_lt_const (show C * 0 < 1 by simp)] with n h
  rw [← mul_div_assoc, div_lt_one (by exact_mod_cast Nat.factorial_pos n)] at h
  refine lt_of_le_of_lt ?_ h
  rw [← pow_mul, mul_comm 4 n, pow_mul]
  have hr : ((UniqueFactorizationMonoid.radical n.factorial : ℕ) : ℝ) ≤ (4 : ℝ) ^ n := by
    exact_mod_cast radical_factorial_le n
  gcongr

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
  refine (eventually_not_powerful_both_of_abc (f := fun n => 2 ^ n) habc ?_).2
  intro C _hC
  filter_upwards [(tendsto_pow_atTop_atTop_of_one_lt (show (1 : ℝ) < 2 by norm_num)).eventually
    (eventually_gt_atTop (C * ((UniqueFactorizationMonoid.radical (2 : ℕ) : ℕ) : ℝ) ^ 4)),
    eventually_gt_atTop 0] with n h hn
  simpa only [UniqueFactorizationMonoid.radical_pow _ hn.ne', Nat.cast_pow, Nat.cast_ofNat] using h

/--
Assuming the *abc* conjecture (`ABC.abc.variants.lt_constant_mul`), $n! + 1$ is powerful for
only finitely many $n$.
-/
@[category research solved, AMS 11]
theorem erdos_936.variants.factorial_add_one_of_abc
    (habc : ∀ ε : ℝ, 0 < ε → ∃ K : ℝ, ∀ (a b c : ℕ), 0 < a → 0 < b → 0 < c →
      ({a, b, c} : Set ℕ).Pairwise Nat.Coprime → a + b = c →
      (c : ℝ) < K * (((a * b * c).primeFactors.prod id : ℕ) : ℝ) ^ (1 + ε)) :
    EventuallyNotPowerful (·! + 1) :=
  (factorials_of_abc habc).1

/--
Assuming the *abc* conjecture (`ABC.abc.variants.lt_constant_mul`), $n! - 1$ is powerful for
only finitely many $n$.
-/
@[category research solved, AMS 11]
theorem erdos_936.variants.factorial_sub_one_of_abc
    (habc : ∀ ε : ℝ, 0 < ε → ∃ K : ℝ, ∀ (a b c : ℕ), 0 < a → 0 < b → 0 < c →
      ({a, b, c} : Set ℕ).Pairwise Nat.Coprime → a + b = c →
      (c : ℝ) < K * (((a * b * c).primeFactors.prod id : ℕ) : ℝ) ^ (1 + ε)) :
    EventuallyNotPowerful (·! - 1) :=
  (factorials_of_abc habc).2

end Erdos936
