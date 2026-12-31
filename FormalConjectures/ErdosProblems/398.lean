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
# Erdős Problem 398

*References:*
 - [erdosproblems.com/398](https://www.erdosproblems.com/398)
 - [Ta26] F. Tariolle, _A Lean Proof of the Brocard–Ramanujan Conjecture_.
   [arXiv:2612.26449](https://arxiv.org/abs/2612.26449) (2026).
 - [Wikipedia: Brocard's problem](https://en.wikipedia.org/wiki/Brocard%27s_problem)
-/

@[expose] public section

open Nat

namespace Erdos398

/--
**Brocard's Problem**
Are the only solutions to
$n! + 1 = m^2$
when $n=4,5,7$?

Tariolle [Ta26] proved this in Lean 4.
-/
@[category research solved, question, AMS 11, formal_proof using lean4 at
  "https://palomar-registry.org/entry.html?id=PALOMAR-2026-12-18-000178&version=1"]
theorem erdos_398 : {n | ∃ m, n ! + 1 = m ^ 2} = {4, 5, 7} := by
  sorry

/--
**Overholt's Theorem (1993)**: Assuming the *abc* conjecture (`ABC.abc.variants.lt_constant_mul`),
Brocard's problem `n! + 1 = m^2` has only finitely many solutions.

*Reference:* M. Overholt, *The Diophantine equation $n! + 1 = m^2$*, Bull. London Math. Soc. 25 (1993), 104.
-/
@[category research solved, AMS 11]
theorem erdos_398.variants.finite_of_abc
    (habc : ∀ ε : ℝ, 0 < ε → ∃ K : ℝ, ∀ (a b c : ℕ), 0 < a → 0 < b → 0 < c →
      ({a, b, c} : Set ℕ).Pairwise Nat.Coprime → a + b = c →
      (c : ℝ) < K * (((a * b * c).primeFactors.prod id : ℕ) : ℝ) ^ (1 + ε)) :
    {n : ℕ | ∃ m : ℕ, n ! + 1 = m ^ 2}.Finite := by
  have hprod_dvd : ∀ {s : Finset ℕ} {f : ℕ → ℕ} {k : ℕ},
      (s : Set ℕ).Pairwise (fun u v => Nat.Coprime (f u) (f v)) →
      (∀ u ∈ s, f u ∣ k) → (∏ u ∈ s, f u) ∣ k := by
    intro s f k hcop hdvd
    classical
    induction s using Finset.induction_on with
    | empty => simp
    | @insert u s hu ih =>
      rw [Finset.prod_insert hu]
      have hcop_u : Nat.Coprime (f u) (∏ v ∈ s, f v) :=
        Nat.Coprime.prod_right fun v hv =>
          hcop (Finset.mem_insert_self u s) (Finset.mem_insert_of_mem hv) (fun h => hu (h ▸ hv))
      exact hcop_u.mul_dvd_of_dvd_of_dvd (hdvd u (Finset.mem_insert_self u s))
        (ih (hcop.mono (by simp)) (fun v hv => hdvd v (Finset.mem_insert_of_mem hv)))
  have hrad_le_self : ∀ {k : ℕ}, 0 < k → k.primeFactors.prod id ≤ k := by
    intro k hk
    have hcop : (k.primeFactors : Set ℕ).Pairwise (fun p q => Nat.Coprime p q) := by
      intro p hp q hq hpq
      exact (Nat.coprime_primes (Nat.prime_of_mem_primeFactors hp)
        (Nat.prime_of_mem_primeFactors hq)).mpr hpq
    exact Nat.le_of_dvd hk (hprod_dvd hcop fun p hp => Nat.dvd_of_mem_primeFactors hp)
  have hone_le_rad : ∀ n : ℕ, 1 ≤ n.primeFactors.prod id := fun n =>
    Finset.one_le_prod fun p hp => (Nat.prime_of_mem_primeFactors hp).one_le
  have hrad_mul_le : ∀ a b : ℕ, (a * b).primeFactors.prod id ≤
      a.primeFactors.prod id * b.primeFactors.prod id := by
    intro a b
    by_cases ha : a = 0
    · subst ha; simpa using hone_le_rad b
    by_cases hb : b = 0
    · subst hb; simpa using hone_le_rad a
    rw [Nat.primeFactors_mul ha hb]
    have hmul := Finset.prod_union_inter (s₁ := a.primeFactors) (s₂ := b.primeFactors) (f := id)
    have hinter : 1 ≤ ∏ p ∈ a.primeFactors ∩ b.primeFactors, p :=
      Finset.one_le_prod fun p hp =>
        (Nat.prime_of_mem_primeFactors (Finset.mem_inter.mp hp).1).one_le
    calc ∏ p ∈ a.primeFactors ∪ b.primeFactors, p
        ≤ (∏ p ∈ a.primeFactors ∪ b.primeFactors, p) *
            (∏ p ∈ a.primeFactors ∩ b.primeFactors, p) := Nat.le_mul_of_pos_right _ hinter
      _ = (∏ p ∈ a.primeFactors, p) * (∏ p ∈ b.primeFactors, p) := hmul
  have hrad_fact : ∀ n : ℕ, n.factorial.primeFactors.prod id ≤ 4 ^ n := by
    intro n
    have hsub : n.factorial.primeFactors ⊆ (Finset.range (n + 1)).filter Nat.Prime := by
      intro p hp
      rw [Nat.mem_primeFactors] at hp
      rw [Finset.mem_filter, Finset.mem_range]
      exact ⟨Nat.lt_succ_of_le (hp.1.dvd_factorial.mp hp.2.1), hp.1⟩
    have hle : n.factorial.primeFactors.prod id ≤ primorial n := by
      unfold primorial
      exact Finset.prod_le_prod_of_subset_of_one_le hsub
        (fun p hp _ => (Finset.mem_filter.mp hp).2.one_le)
    exact le_trans hle (primorial_le_four_pow n)
  have hpow_fact : ∀ N n : ℕ, N ≤ n → N ^ (n - N) ≤ n.factorial := by
    intro N n hN
    induction n, hN using Nat.le_induction with
    | base =>
      rw [Nat.sub_self, pow_zero]
      exact Nat.factorial_pos N
    | succ k hk ih =>
      have hsub : k + 1 - N = (k - N) + 1 := by omega
      rw [hsub, pow_succ, Nat.factorial_succ]
      have h1 : N ≤ k + 1 := by omega
      calc N ^ (k - N) * N ≤ k.factorial * N := Nat.mul_le_mul_right N ih
        _ ≤ k.factorial * (k + 1) := Nat.mul_le_mul_left _ h1
        _ = (k + 1) * k.factorial := mul_comm _ _
  have hpair_add : ∀ {A B C : ℕ}, Nat.Coprime A B → A + B = C →
      ({A, B, C} : Set ℕ).Pairwise Nat.Coprime := by
    intro A B C hAB hadd
    have hAC : Nat.Coprime A C := by rw [← hadd]; exact Nat.coprime_self_add_right.mpr hAB
    have hBC : Nat.Coprime B C := by
      rw [← hadd, add_comm]; exact Nat.coprime_self_add_right.mpr hAB.symm
    intro u hu v hv huv
    simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hu hv
    rcases hu with rfl | rfl | rfl <;> rcases hv with rfl | rfl | rfl
    · exact absurd rfl huv
    · exact hAB
    · exact hAC
    · exact hAB.symm
    · exact absurd rfl huv
    · exact hBC
    · exact hAC.symm
    · exact hBC.symm
    · exact absurd rfl huv
  obtain ⟨K, hK⟩ := habc (1 / 2 : ℝ) (by norm_num)
  obtain ⟨K', hK'_pos, hK_le⟩ : ∃ K' : ℝ, 0 < K' ∧ K ≤ K' :=
    ⟨max K 1, lt_of_lt_of_le zero_lt_one (le_max_right K 1), le_max_left K 1⟩
  obtain ⟨N0, hN0_eq_val⟩ : ∃ N0 : ℕ, N0 = 8192 := ⟨8192, rfl⟩
  obtain ⟨M, hM_ge, hM_ge_N0⟩ : ∃ M : ℕ, K' ^ (4 : ℕ) * (N0 : ℝ) ^ N0 ≤ (M : ℝ) ∧ N0 ≤ M :=
    ⟨Nat.ceil (K' ^ (4 : ℕ) * (N0 : ℝ) ^ N0) + N0,
      by push_cast; linarith [Nat.le_ceil (K' ^ (4 : ℕ) * (N0 : ℝ) ^ N0)],
      Nat.le_add_left _ _⟩
  refine (Set.finite_le_nat M).subset ?_
  intro n ⟨m, hm⟩
  show n ≤ M
  by_cases hn_small : n ≤ N0
  · exact le_trans hn_small hM_ge_N0
  push Not at hn_small
  have hm_pos : 0 < m := by
    by_contra hm0
    have : m = 0 := by omega
    subst this; simp at hm
  let a : ℕ := 1
  let b : ℕ := n.factorial
  let c : ℕ := m ^ 2
  have ha_pos : 0 < a := by decide
  have hb_pos : 0 < b := Nat.factorial_pos n
  have hc_pos : 0 < c := pow_pos hm_pos 2
  have hadd : a + b = c := by dsimp only [a, b, c]; omega
  have hcop : ({a, b, c} : Set ℕ).Pairwise Nat.Coprime :=
    hpair_add (Nat.coprime_one_left b) hadd
  have habc_n := hK a b c ha_pos hb_pos hc_pos hcop hadd
  have hrad_c : c.primeFactors.prod id = m.primeFactors.prod id := by
    dsimp only [c]
    rw [Nat.primeFactors_pow m (by decide)]
  have hrad_abc : (a * b * c).primeFactors.prod id ≤ 4 ^ n * m := by
    have h1 : a * b * c = n.factorial * c := by dsimp only [a, b]; ring
    rw [h1]
    calc (n.factorial * c).primeFactors.prod id
        ≤ n.factorial.primeFactors.prod id * c.primeFactors.prod id := hrad_mul_le _ _
      _ = n.factorial.primeFactors.prod id * m.primeFactors.prod id := by rw [hrad_c]
      _ ≤ 4 ^ n * m := Nat.mul_le_mul (hrad_fact n) (hrad_le_self hm_pos)
  have hm_r_pos : (0 : ℝ) < (m : ℝ) := Nat.cast_pos.mpr hm_pos
  have h4n_r : ((4 ^ n : ℕ) : ℝ) ^ (3 / 2 : ℝ) = (8 : ℝ) ^ n := by
    push_cast
    rw [← Real.rpow_natCast (4 : ℝ) n, ← Real.rpow_mul (by norm_num)]
    have h4 : (4 : ℝ) = (2 : ℝ) ^ (2 : ℝ) := by norm_num
    rw [h4, ← Real.rpow_mul (by norm_num)]
    have hexp : (2 : ℝ) * ((n : ℝ) * (3 / 2 : ℝ)) = (3 : ℝ) * (n : ℝ) := by ring
    rw [hexp, Real.rpow_mul (by norm_num), Real.rpow_natCast]
    norm_num
  have hm2_lt : (m : ℝ) ^ (2 : ℕ) < K' * (8 : ℝ) ^ n * (m : ℝ) ^ (3 / 2 : ℝ) := by
    have hrad_32 : (((a * b * c).primeFactors.prod id : ℕ) : ℝ) ^ (1 + (1 / 2 : ℝ)) ≤
        (8 : ℝ) ^ n * (m : ℝ) ^ (3 / 2 : ℝ) := by
      have h1 : (((a * b * c).primeFactors.prod id : ℕ) : ℝ) ^ (1 + (1 / 2 : ℝ)) ≤
          ((4 ^ n * m : ℕ) : ℝ) ^ (3 / 2 : ℝ) := by
        rw [show (1 + (1 / 2 : ℝ)) = 3 / 2 by norm_num]
        exact Real.rpow_le_rpow (Nat.cast_nonneg _) (by exact_mod_cast hrad_abc) (by norm_num)
      have hcast : ((4 ^ n * m : ℕ) : ℝ) = ((4 ^ n : ℕ) : ℝ) * (m : ℝ) := by push_cast; rfl
      rw [hcast, Real.mul_rpow (Nat.cast_nonneg _) (Nat.cast_nonneg _), h4n_r] at h1
      exact h1
    have hc_cast : (c : ℝ) = (m : ℝ) ^ (2 : ℕ) := by dsimp only [c]; push_cast; rfl
    rw [hc_cast] at habc_n
    calc (m : ℝ) ^ (2 : ℕ)
        < K * (((a * b * c).primeFactors.prod id : ℕ) : ℝ) ^ (1 + (1 / 2 : ℝ)) := habc_n
      _ ≤ K' * (((a * b * c).primeFactors.prod id : ℕ) : ℝ) ^ (1 + (1 / 2 : ℝ)) := by gcongr
      _ ≤ K' * ((8 : ℝ) ^ n * (m : ℝ) ^ (3 / 2 : ℝ)) := by gcongr
      _ = K' * (8 : ℝ) ^ n * (m : ℝ) ^ (3 / 2 : ℝ) := by ring
  have hm_half_lt : (m : ℝ) ^ (1 / 2 : ℝ) < K' * (8 : ℝ) ^ n := by
    have hsplit : (m : ℝ) ^ (2 : ℕ) = (m : ℝ) ^ (3 / 2 : ℝ) * (m : ℝ) ^ (1 / 2 : ℝ) := by
      rw [← Real.rpow_add hm_r_pos, ← Real.rpow_natCast (m : ℝ) 2]
      congr 1; norm_num
    have h32_pos : (0 : ℝ) < (m : ℝ) ^ (3 / 2 : ℝ) := Real.rpow_pos_of_pos hm_r_pos _
    have hmul : (m : ℝ) ^ (3 / 2 : ℝ) * (m : ℝ) ^ (1 / 2 : ℝ) <
        (m : ℝ) ^ (3 / 2 : ℝ) * (K' * (8 : ℝ) ^ n) := by
      rw [← hsplit]; linarith only [hm2_lt]
    exact lt_of_mul_lt_mul_left hmul h32_pos.le
  have hm2_bound : (m : ℝ) ^ (2 : ℕ) < K' ^ (4 : ℕ) * (4096 : ℝ) ^ n := by
    have h4 := pow_lt_pow_left₀ hm_half_lt (Real.rpow_nonneg hm_r_pos.le _) (by decide : 4 ≠ 0)
    rw [← Real.rpow_natCast ((m : ℝ) ^ (1 / 2 : ℝ)) 4, ← Real.rpow_mul hm_r_pos.le] at h4
    have hexp : (1 / 2 : ℝ) * (4 : ℕ) = (2 : ℕ) := by norm_num
    rw [hexp, Real.rpow_natCast] at h4
    have hrhs : (K' * (8 : ℝ) ^ n) ^ (4 : ℕ) = K' ^ (4 : ℕ) * (4096 : ℝ) ^ n := by
      rw [mul_pow, ← pow_mul, mul_comm n 4, pow_mul]
      norm_num
    rw [hrhs] at h4
    exact h4
  have hfact_lower : (N0 : ℝ) ^ (n - N0) ≤ (n.factorial : ℝ) := by
    exact_mod_cast hpow_fact N0 n hn_small.le
  have hfact_lt_m2 : (n.factorial : ℝ) < (m : ℝ) ^ (2 : ℕ) := by
    have : n.factorial < m ^ 2 := by omega
    exact_mod_cast this
  have hcomb : (N0 : ℝ) ^ (n - N0) < K' ^ (4 : ℕ) * (4096 : ℝ) ^ n :=
    lt_trans (lt_of_le_of_lt hfact_lower hfact_lt_m2) hm2_bound
  have h2n_lt : (2 : ℝ) ^ n < K' ^ (4 : ℕ) * (N0 : ℝ) ^ N0 := by
    have hN0_eq : (N0 : ℝ) ^ n = (N0 : ℝ) ^ (n - N0) * (N0 : ℝ) ^ N0 := by
      rw [← pow_add, Nat.sub_add_cancel hn_small.le]
    have hN0_split : (N0 : ℝ) ^ n = (2 : ℝ) ^ n * (4096 : ℝ) ^ n := by
      rw [← mul_pow, hN0_eq_val]; norm_num
    have hN0_pow_pos : (0 : ℝ) < (N0 : ℝ) ^ N0 := pow_pos (by rw [hN0_eq_val]; norm_num) N0
    have hmul : (N0 : ℝ) ^ (n - N0) * (N0 : ℝ) ^ N0 <
        K' ^ (4 : ℕ) * (4096 : ℝ) ^ n * (N0 : ℝ) ^ N0 :=
      mul_lt_mul_of_pos_right hcomb hN0_pow_pos
    rw [← hN0_eq, hN0_split] at hmul
    have h4096_pos : (0 : ℝ) < (4096 : ℝ) ^ n := by positivity
    have hmul' : (2 : ℝ) ^ n * (4096 : ℝ) ^ n <
        (K' ^ (4 : ℕ) * (N0 : ℝ) ^ N0) * (4096 : ℝ) ^ n := by linarith only [hmul]
    exact lt_of_mul_lt_mul_right hmul' h4096_pos.le
  have hn_lt_2n : (n : ℝ) < (2 : ℝ) ^ n := by exact_mod_cast Nat.lt_two_pow_self
  have hfinal : (n : ℝ) < (M : ℝ) := lt_of_lt_of_le (lt_trans hn_lt_2n h2n_lt) hM_ge
  exact le_of_lt (Nat.cast_lt.mp hfinal)

end Erdos398
