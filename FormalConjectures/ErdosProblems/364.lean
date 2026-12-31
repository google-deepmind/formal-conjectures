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
# Erdős Problem 364

*Reference:* [erdosproblems.com/364](https://www.erdosproblems.com/364)

*Claimed proof:*
- [OAI26] OpenAI, *The Erdős–Mollin–Walsh conjecture and gaps in powerful progressions*,
  OpenAI Math Release preprint (December 2026, not yet refereed),
  [preprint](https://github.com/openai/math/blob/d8a83e95f2784780115951f4e26343f0de305676/preprints/The-Erdos-Mollin-Walsh-conjecture-and-gaps-in-powerful-progressions-December-14-2026/paper.pdf).
  Theorem 1.1 states that if $n - d$, $n$, $n + d$ are powerful with $n > d > 0$, then $d \ge 3$.
  The case $d = 1$ is `erdos_364`. There is no Lean proof.
-/

@[expose] public section

open Nat

namespace Erdos364

/--
There is no consecutive triple of powerful numbers.

OpenAI has announced a proof [OAI26] (preprint, not yet refereed).
-/
@[category research open, AMS 11]
theorem erdos_364 :
    ¬ ∃ (n : ℕ), Powerful n ∧ Powerful (n + 1) ∧ Powerful (n + 2) := by
  sorry

/--
Erdős [Er76d] conjectured a stronger statement: if $n_k$ is the $k$th powerful number,
then $n_{k+2} - n_k > n_k^c$ for some constant $c > 0$.

[Er76d] Erdős, P., Problems and results on number theoretic properties of consecutive integers and related questions. Proceedings of the Fifth Manitoba Conference on Numerical Mathematics (Univ. Manitoba, Winnipeg, Man., 1975) (1976), 25-44.
-/
@[category research open, AMS 11]
theorem erdos_364.variants.strong :
    ∃ (c : ℝ) (h : c > 0), ∀ (k : ℕ),
    Nat.nth Powerful (k + 2) - Nat.nth Powerful k > (Nat.nth Powerful k : ℝ) ^ c := by
  sorry

/--
There is no quadruple of powerful numbers, since at least one of the four numbers must be
$2 \pmod{4}$, which cannot be powerful (since $2$ divides it, but $2^2$ does not).
-/
@[category textbook, AMS 11]
theorem erdos_364.variants.weak :
    ¬ ∃ (n : ℕ), Powerful n ∧ Powerful (n + 1) ∧ Powerful (n + 2) ∧ Powerful (n + 3) := by
  intro h
  obtain ⟨n, hn⟩ := h
  have h2mod4 : n % 4 = 2 ∨ (n + 1) % 4 = 2 ∨ (n + 2) % 4 = 2 ∨ (n + 3) % 4 = 2 := by omega
  rcases h2mod4 with (_|_|_|_) <;>
  simp_all [not_full_of_prime_mod_prime_sq _ 1 (Nat.prime_two)]

/--
Assuming the *abc* conjecture (`ABC.abc.variants.lt_constant_mul`), there are only finitely many
triples of consecutive powerful numbers `(n, n + 1, n + 2)`.
-/
@[category research solved, AMS 11]
theorem erdos_364.variants.finite_of_abc
    (habc : ∀ ε : ℝ, 0 < ε → ∃ K : ℝ, ∀ (a b c : ℕ), 0 < a → 0 < b → 0 < c →
      ({a, b, c} : Set ℕ).Pairwise Nat.Coprime → a + b = c →
      (c : ℝ) < K * (((a * b * c).primeFactors.prod id : ℕ) : ℝ) ^ (1 + ε)) :
    {n : ℕ | Powerful n ∧ Powerful (n + 1) ∧ Powerful (n + 2)}.Finite := by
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
  have hrad_sq : ∀ {m : ℕ}, 0 < m → Powerful m → (m.primeFactors.prod id) ^ 2 ≤ m := by
    intro m hm hp
    rw [← Finset.prod_pow]
    have hcop : (m.primeFactors : Set ℕ).Pairwise (fun p q => Nat.Coprime (p ^ 2) (q ^ 2)) := by
      intro p hpm q hqm hpq
      exact ((Nat.coprime_primes (Nat.prime_of_mem_primeFactors hpm)
        (Nat.prime_of_mem_primeFactors hqm)).mpr hpq).pow 2 2
    have hdvd : (∏ p ∈ m.primeFactors, p ^ 2) ∣ m :=
      hprod_dvd hcop fun p hpm => hp p hpm
    exact Nat.le_of_dvd hm hdvd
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
  obtain ⟨K, hK⟩ := habc (1 / 4 : ℝ) (by norm_num)
  obtain ⟨K', hK'_pos, hK_le⟩ : ∃ K' : ℝ, 0 < K' ∧ K ≤ K' :=
    ⟨max K 1, lt_of_lt_of_le zero_lt_one (le_max_right K 1), le_max_left K 1⟩
  obtain ⟨M, hM_ge⟩ : ∃ M : ℕ, (K' * (2 : ℝ) ^ (15 / 8 : ℝ)) ^ (8 : ℕ) ≤ (M : ℝ) :=
    ⟨Nat.ceil ((K' * (2 : ℝ) ^ (15 / 8 : ℝ)) ^ (8 : ℕ)) + 1, by
      push_cast; linarith [Nat.le_ceil ((K' * (2 : ℝ) ^ (15 / 8 : ℝ)) ^ (8 : ℕ))]⟩
  refine (Set.finite_le_nat M).subset ?_
  intro n ⟨hp0, hp1, hp2⟩
  show n ≤ M
  by_cases hn0 : n = 0
  · subst hn0; omega
  have hn_pos : 0 < n := Nat.pos_of_ne_zero hn0
  let a : ℕ := 1
  let b : ℕ := n * (n + 2)
  let c : ℕ := (n + 1) ^ 2
  have ha_pos : 0 < a := by decide
  have hb_pos : 0 < b := by positivity
  have hc_pos : 0 < c := by positivity
  have hadd : a + b = c := by dsimp only [a, b, c]; ring
  have hcop : ({a, b, c} : Set ℕ).Pairwise Nat.Coprime :=
    hpair_add (Nat.coprime_one_left b) hadd
  have habc_n := hK a b c ha_pos hb_pos hc_pos hcop hadd
  have hrad_c : c.primeFactors.prod id = (n + 1).primeFactors.prod id := by
    dsimp only [c]
    rw [Nat.primeFactors_pow (n + 1) (by decide)]
  have hrad_abc : (a * b * c).primeFactors.prod id ≤
      n.primeFactors.prod id * (n + 2).primeFactors.prod id * (n + 1).primeFactors.prod id := by
    have h1 : a * b * c = (n * (n + 2)) * c := by dsimp only [a, b]; ring
    rw [h1]
    calc ((n * (n + 2)) * c).primeFactors.prod id
        ≤ (n * (n + 2)).primeFactors.prod id * c.primeFactors.prod id := hrad_mul_le _ _
      _ ≤ (n.primeFactors.prod id * (n + 2).primeFactors.prod id) * (n + 1).primeFactors.prod id := by
          rw [hrad_c]
          exact Nat.mul_le_mul_right _ (hrad_mul_le n (n + 2))
  have hrad_sq_real : (((a * b * c).primeFactors.prod id : ℕ) : ℝ) ^ (2 : ℕ) ≤
      ((n + 1 : ℕ) : ℝ) ^ (3 : ℕ) * 2 ^ (3 : ℕ) := by
    have h0 := hrad_sq hn_pos hp0
    have h1 := hrad_sq (show 0 < n + 1 by omega) hp1
    have h2 := hrad_sq (show 0 < n + 2 by omega) hp2
    have hprod_nat : ((a * b * c).primeFactors.prod id) ^ 2 ≤ n * (n + 2) * (n + 1) := by
      calc ((a * b * c).primeFactors.prod id) ^ 2
          ≤ (n.primeFactors.prod id * (n + 2).primeFactors.prod id *
              (n + 1).primeFactors.prod id) ^ 2 := Nat.pow_le_pow_left hrad_abc 2
        _ = (n.primeFactors.prod id) ^ 2 * ((n + 2).primeFactors.prod id) ^ 2 *
              ((n + 1).primeFactors.prod id) ^ 2 := by ring
        _ ≤ n * (n + 2) * (n + 1) := Nat.mul_le_mul (Nat.mul_le_mul h0 h2) h1
    have hle_2 : n * (n + 2) * (n + 1) ≤ (n + 1) ^ 3 * 2 ^ 3 := by
      have : n ≤ n + 1 := by omega
      have : n + 2 ≤ 2 * (n + 1) := by omega
      nlinarith
    exact_mod_cast le_trans hprod_nat hle_2
  have hrad_r : (((a * b * c).primeFactors.prod id : ℕ) : ℝ) ≤
      (2 * ((n + 1 : ℕ) : ℝ)) ^ (3 / 2 : ℝ) := by
    have hbase_nn : (0 : ℝ) ≤ 2 * ((n + 1 : ℕ) : ℝ) := by positivity
    have hrhs_nn : (0 : ℝ) ≤ (2 * ((n + 1 : ℕ) : ℝ)) ^ (3 / 2 : ℝ) := Real.rpow_nonneg hbase_nn _
    have hlhs_nn : (0 : ℝ) ≤ (((a * b * c).primeFactors.prod id : ℕ) : ℝ) := Nat.cast_nonneg _
    have hsq_eq : ((2 * ((n + 1 : ℕ) : ℝ)) ^ (3 / 2 : ℝ)) ^ (2 : ℕ) =
        ((n + 1 : ℕ) : ℝ) ^ (3 : ℕ) * 2 ^ (3 : ℕ) := by
      rw [← Real.rpow_natCast ((2 * ((n + 1 : ℕ) : ℝ)) ^ (3 / 2 : ℝ)) 2,
          ← Real.rpow_mul hbase_nn]
      have h3 : (3 / 2 : ℝ) * (2 : ℕ) = (3 : ℕ) := by norm_num
      rw [h3, Real.rpow_natCast]
      ring
    nlinarith only [hrad_sq_real, hsq_eq, hrhs_nn, hlhs_nn]
  have hbound : ((n + 1 : ℕ) : ℝ) ^ (2 : ℕ) <
      K' * (2 : ℝ) ^ (15 / 8 : ℝ) * ((n + 1 : ℕ) : ℝ) ^ (15 / 8 : ℝ) := by
    have hrad_54 : (((a * b * c).primeFactors.prod id : ℕ) : ℝ) ^ (1 + (1 / 4 : ℝ)) ≤
        (2 : ℝ) ^ (15 / 8 : ℝ) * ((n + 1 : ℕ) : ℝ) ^ (15 / 8 : ℝ) := by
      have h1 : (((a * b * c).primeFactors.prod id : ℕ) : ℝ) ^ (1 + (1 / 4 : ℝ)) ≤
          ((2 * ((n + 1 : ℕ) : ℝ)) ^ (3 / 2 : ℝ)) ^ (1 + (1 / 4 : ℝ)) :=
        Real.rpow_le_rpow (Nat.cast_nonneg _) hrad_r (by norm_num)
      rw [← Real.rpow_mul (by positivity),
          show (3 / 2 : ℝ) * (1 + 1 / 4) = 15 / 8 by norm_num,
          Real.mul_rpow (by norm_num) (Nat.cast_nonneg _)] at h1
      exact h1
    have hc_cast : (c : ℝ) = ((n + 1 : ℕ) : ℝ) ^ (2 : ℕ) := by dsimp only [c]; push_cast; rfl
    rw [hc_cast] at habc_n
    calc ((n + 1 : ℕ) : ℝ) ^ (2 : ℕ)
        < K * (((a * b * c).primeFactors.prod id : ℕ) : ℝ) ^ (1 + (1 / 4 : ℝ)) := habc_n
      _ ≤ K' * (((a * b * c).primeFactors.prod id : ℕ) : ℝ) ^ (1 + (1 / 4 : ℝ)) := by gcongr
      _ ≤ K' * ((2 : ℝ) ^ (15 / 8 : ℝ) * ((n + 1 : ℕ) : ℝ) ^ (15 / 8 : ℝ)) := by gcongr
      _ = K' * (2 : ℝ) ^ (15 / 8 : ℝ) * ((n + 1 : ℕ) : ℝ) ^ (15 / 8 : ℝ) := by ring
  have hnp1_pos : (0 : ℝ) < ((n + 1 : ℕ) : ℝ) := by positivity
  have hpow18 : ((n + 1 : ℕ) : ℝ) ^ (1 / 8 : ℝ) < K' * (2 : ℝ) ^ (15 / 8 : ℝ) := by
    have hsplit : ((n + 1 : ℕ) : ℝ) ^ (2 : ℕ) =
        ((n + 1 : ℕ) : ℝ) ^ (15 / 8 : ℝ) * ((n + 1 : ℕ) : ℝ) ^ (1 / 8 : ℝ) := by
      rw [← Real.rpow_add hnp1_pos, ← Real.rpow_natCast ((n + 1 : ℕ) : ℝ) 2]
      congr 1; norm_num
    have h15_pos : (0 : ℝ) < ((n + 1 : ℕ) : ℝ) ^ (15 / 8 : ℝ) := Real.rpow_pos_of_pos hnp1_pos _
    have hmul : ((n + 1 : ℕ) : ℝ) ^ (15 / 8 : ℝ) * ((n + 1 : ℕ) : ℝ) ^ (1 / 8 : ℝ) <
        ((n + 1 : ℕ) : ℝ) ^ (15 / 8 : ℝ) * (K' * (2 : ℝ) ^ (15 / 8 : ℝ)) := by
      rw [← hsplit]; linarith only [hbound]
    exact lt_of_mul_lt_mul_left hmul h15_pos.le
  have hnp1_lt : ((n + 1 : ℕ) : ℝ) < (K' * (2 : ℝ) ^ (15 / 8 : ℝ)) ^ (8 : ℕ) := by
    have h8 := pow_lt_pow_left₀ hpow18 (Real.rpow_nonneg hnp1_pos.le _) (by decide : 8 ≠ 0)
    rw [← Real.rpow_natCast (((n + 1 : ℕ) : ℝ) ^ (1 / 8 : ℝ)) 8,
        ← Real.rpow_mul hnp1_pos.le] at h8
    have h18 : (1 / 8 : ℝ) * (8 : ℕ) = 1 := by norm_num
    rw [h18, Real.rpow_one] at h8
    exact h8
  have hfinal : ((n + 1 : ℕ) : ℝ) < (M : ℝ) := lt_of_lt_of_le hnp1_lt hM_ge
  have hnat : n + 1 < M := Nat.cast_lt.mp hfinal
  omega

end Erdos364
