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
# Catalan's conjecture and related Diophantine equations

*References:*
- [Wikipedia - Catalan's conjecture](https://en.wikipedia.org/wiki/Catalan%27s_conjecture)
- [arXiv:2507.12397](https://arxiv.org/abs/2507.12397) (Lebesgue-Nagell equation)
-/

@[expose] public section

namespace Catalan

set_option linter.style.formal_proof_palomar false in
/--
The only natural number solution to the equation $x^a - y^b = 1$ such that $a, b > 1$ and
$x, y > 0$ is given by $a = 2$, $b = 3$, $x = 3$, and $y = 2$.
-/
@[category research solved, AMS 11,
  formal_proof using lean4 at "https://github.com/cadamcat/catalan-lean4/blob/4bf1f742eb341decbdfc59ec56e1616f4d13e33b/Catalan/Final/Assembly.lean#L32",
  formal_proof using lean4 at
  "https://palomar-registry.org/entry.html?id=PALOMAR-2026-10-06-000009"]
theorem catalans_conjecture (a b x y : ℕ) (ha : 1 < a) (hb : 1 < b) (hx : 0 < x) (hy : 0 < y)
    (heq : x ^ a - y ^ b = 1) : a = 2 ∧ b = 3 ∧ x = 3 ∧ y = 2 := by
  sorry

/--
For positive integers a, b, and c, there are only finitely many positive solutions (x, y, m, n) to the
equation $ax^n - by^m = c$ where $(m, n) \neq (2, 2)$ and $x, y > 1$.

The conjecture holds: Høystad gave a Lean proof, registered as
[PALOMAR-2026-12-19-000014](https://palomar-registry.org/entry.html?id=PALOMAR-2026-12-19-000014).
-/
@[category research solved, AMS 11, formal_proof using lean4 at
  "https://palomar-registry.org/entry.html?id=PALOMAR-2026-12-19-000014"]
theorem pillais_conjecture (a b c : ℕ) (ha : 0 < a) (hb : 0 < b) (hc : 0 < c) :
    { (x, y, m, n) : (ℕ × ℕ × ℕ × ℕ) |
      1 < x ∧ 1 < y ∧ 1 < m ∧ 1 < n ∧ (m, n) ≠ (2, 2) ∧
      a * x^n - b * y^m = c }.Finite := by
  sorry

/--
Assuming the *abc* conjecture (`ABC.abc.variants.lt_constant_mul`), Pillai's conjecture holds:
for positive integers $a, b, c$, there are only finitely many natural-number solutions
$(x, y, m, n)$ with $x, y, m, n > 1$, $(m, n) \neq (2, 2)$, and $a x^n - b y^m = c$.
-/
@[category research solved, AMS 11]
theorem pillais_conjecture.variants.of_abc
    (habc : ∀ ε : ℝ, 0 < ε → ∃ K : ℝ, ∀ (a b c : ℕ), 0 < a → 0 < b → 0 < c →
      ({a, b, c} : Set ℕ).Pairwise Nat.Coprime → a + b = c →
      (c : ℝ) < K * (((a * b * c).primeFactors.prod id : ℕ) : ℝ) ^ (1 + ε))
    (a b c : ℕ) (ha : 0 < a) (hb : 0 < b) (hc : 0 < c) :
    { (x, y, m, n) : (ℕ × ℕ × ℕ × ℕ) |
      1 < x ∧ 1 < y ∧ 1 < m ∧ 1 < n ∧ (m, n) ≠ (2, 2) ∧
      a * x^n - b * y^m = c }.Finite := by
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
  have hrad_le_of_prime : ∀ {u v : ℕ}, 0 < v →
      (∀ p : ℕ, p.Prime → p ∣ u → p ∣ v) → u.primeFactors.prod id ≤ v := by
    intro u v hv h
    have hsub : u.primeFactors ⊆ v.primeFactors := by
      intro p hp
      rw [Nat.mem_primeFactors] at hp ⊢
      exact ⟨hp.1, h p hp.1 hp.2.1, hv.ne'⟩
    have hle : u.primeFactors.prod id ≤ v.primeFactors.prod id :=
      Finset.prod_le_prod_of_subset_of_one_le hsub
        (fun p hp _ => (Nat.prime_of_mem_primeFactors hp).one_le)
    have hcop : (v.primeFactors : Set ℕ).Pairwise (fun p q => Nat.Coprime p q) := by
      intro p hp q hq hpq
      exact (Nat.coprime_primes (Nat.prime_of_mem_primeFactors hp)
        (Nat.prime_of_mem_primeFactors hq)).mpr hpq
    exact le_trans hle (Nat.le_of_dvd hv
      (hprod_dvd hcop (fun p hp => Nat.dvd_of_mem_primeFactors hp)))
  obtain ⟨K, hK⟩ := habc (1 / 10 : ℝ) (by norm_num)
  let K' : ℝ := max K 1
  have hK'pos : 0 < K' := lt_of_lt_of_le zero_lt_one (le_max_right K 1)
  let Bconst : ℝ := K' * ((a * b * c : ℕ) : ℝ) ^ (11 / 10 : ℝ) * (c : ℝ) ^ (11 / 12 : ℝ)
  obtain ⟨M, hM⟩ := exists_nat_gt (Bconst ^ 12)
  let L : ℕ := c * M
  refine (Set.finite_Iic (L, L, L, L)).subset ?_
  rintro ⟨x, y, m, n⟩ ⟨hx, hy, hm, hn, hmn, heq⟩
  have hadd_orig : b * y ^ m + c = a * x ^ n := by omega
  let d : ℕ := Nat.gcd (b * y ^ m) c
  have hd_pos : 0 < d := Nat.gcd_pos_of_pos_right _ hc
  have hd_le_c : d ≤ c := Nat.le_of_dvd hc (Nat.gcd_dvd_right _ _)
  have hd_by : d ∣ b * y ^ m := Nat.gcd_dvd_left _ _
  have hd_c : d ∣ c := Nat.gcd_dvd_right _ _
  have hd_ax : d ∣ a * x ^ n := hadd_orig ▸ dvd_add hd_by hd_c
  let A : ℕ := (b * y ^ m) / d
  let B : ℕ := c / d
  let C : ℕ := (a * x ^ n) / d
  have hA_mul : d * A = b * y ^ m := Nat.mul_div_cancel' hd_by
  have hB_mul : d * B = c := Nat.mul_div_cancel' hd_c
  have hC_mul : d * C = a * x ^ n := Nat.mul_div_cancel' hd_ax
  have hApos : 0 < A := by
    have : 0 < b * y ^ m := by positivity
    nlinarith
  have hBpos' : 0 < B := by nlinarith
  have hCpos : 0 < C := by
    have : 0 < a * x ^ n := by positivity
    nlinarith
  have hABC_add : A + B = C := by
    apply Nat.eq_of_mul_eq_mul_left hd_pos
    rw [mul_add, hA_mul, hB_mul, hC_mul, hadd_orig]
  have hcop_AB : Nat.Coprime A B := Nat.coprime_div_gcd_div_gcd hd_pos
  have hpw : ({A, B, C} : Set ℕ).Pairwise Nat.Coprime := by
    have hAC : Nat.Coprime A C := by rw [← hABC_add]; exact Nat.coprime_self_add_right.mpr hcop_AB
    have hBC : Nat.Coprime B C := by
      rw [← hABC_add, add_comm]; exact Nat.coprime_self_add_right.mpr hcop_AB.symm
    intro u hu v hv huv
    simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hu hv
    rcases hu with rfl | rfl | rfl <;> rcases hv with rfl | rfl | rfl
    · exact absurd rfl huv
    · exact hcop_AB
    · exact hAC
    · exact hcop_AB.symm
    · exact absurd rfl huv
    · exact hBC
    · exact hAC.symm
    · exact hBC.symm
    · exact absurd rfl huv
  have habc_ineq := hK A B C hApos hBpos' hCpos hpw hABC_add
  have hrad_le_nat : (A * B * C).primeFactors.prod id ≤ a * b * c * x * y := by
    refine hrad_le_of_prime (by positivity) fun p hp hpdvd => ?_
    have hABC_dvd : A * B * C ∣ (b * y ^ m) * c * (a * x ^ n) :=
      mul_dvd_mul (mul_dvd_mul ⟨d, by linarith⟩ ⟨d, by linarith⟩) ⟨d, by linarith⟩
    rcases hp.dvd_mul.mp (dvd_trans hpdvd hABC_dvd) with hbc_y | hax
    · rcases hp.dvd_mul.mp hbc_y with hby | hpc
      · rcases hp.dvd_mul.mp hby with hpb | hpym
        · exact dvd_trans hpb ⟨a * c * x * y, by ring⟩
        · exact dvd_trans (hp.dvd_of_dvd_pow hpym) ⟨a * b * c * x, by ring⟩
      · exact dvd_trans hpc ⟨a * b * x * y, by ring⟩
    · rcases hp.dvd_mul.mp hax with hpa | hpxn
      · exact dvd_trans hpa ⟨b * c * x * y, by ring⟩
      · exact dvd_trans (hp.dvd_of_dvd_pow hpxn) ⟨a * b * c * y, by ring⟩
  have hdC_pos : (0 : ℝ) < ((d * C : ℕ) : ℝ) := Nat.cast_pos.mpr (by positivity)
  have hdC_ge_one : (1 : ℝ) ≤ ((d * C : ℕ) : ℝ) := by
    exact_mod_cast (show 1 ≤ d * C by nlinarith)
  have hx_le : (x : ℝ) ≤ ((d * C : ℕ) : ℝ) ^ ((1 : ℝ) / (n : ℝ)) := by
    have hxn : (x : ℝ) ^ (n : ℕ) ≤ ((d * C : ℕ) : ℝ) := by
      exact_mod_cast (show x ^ n ≤ d * C by rw [hC_mul]; exact Nat.le_mul_of_pos_left _ ha)
    have hn_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr (by omega)
    calc
      (x : ℝ) = ((x : ℝ) ^ (n : ℕ)) ^ ((1 : ℝ) / (n : ℝ)) := by
        rw [← Real.rpow_natCast (x : ℝ) n, ← Real.rpow_mul (Nat.cast_nonneg x)]
        have : (n : ℝ) * (1 / (n : ℝ)) = 1 := by field_simp
        rw [this, Real.rpow_one]
      _ ≤ ((d * C : ℕ) : ℝ) ^ ((1 : ℝ) / (n : ℝ)) :=
        Real.rpow_le_rpow (pow_nonneg (Nat.cast_nonneg x) n) hxn (by positivity)
  have hy_le : (y : ℝ) ≤ ((d * C : ℕ) : ℝ) ^ ((1 : ℝ) / (m : ℝ)) := by
    have hym : (y : ℝ) ^ (m : ℕ) ≤ ((d * C : ℕ) : ℝ) := by
      have : y ^ m ≤ d * C := by
        rw [hC_mul, ← hadd_orig]
        exact le_trans (Nat.le_mul_of_pos_left _ hb) (Nat.le_add_right _ _)
      exact_mod_cast this
    have hm_pos : (0 : ℝ) < (m : ℝ) := Nat.cast_pos.mpr (by omega)
    calc
      (y : ℝ) = ((y : ℝ) ^ (m : ℕ)) ^ ((1 : ℝ) / (m : ℝ)) := by
        rw [← Real.rpow_natCast (y : ℝ) m, ← Real.rpow_mul (Nat.cast_nonneg y)]
        have : (m : ℝ) * (1 / (m : ℝ)) = 1 := by field_simp
        rw [this, Real.rpow_one]
      _ ≤ ((d * C : ℕ) : ℝ) ^ ((1 : ℝ) / (m : ℝ)) :=
        Real.rpow_le_rpow (pow_nonneg (Nat.cast_nonneg y) m) hym (by positivity)
  have hinv_sum : (1 : ℝ) / (m : ℝ) + (1 : ℝ) / (n : ℝ) ≤ 5 / 6 := by
    have hcases : (2 ≤ m ∧ 3 ≤ n) ∨ (3 ≤ m ∧ 2 ≤ n) := by
      by_cases hm2 : m = 2
      · left; refine ⟨by omega, ?_⟩; by_contra hlt; exact hmn (by ext <;> omega)
      · right; omega
    rcases hcases with ⟨hm2, hn3⟩ | ⟨hm3, hn2⟩
    · have h1 : (1 : ℝ) / (m : ℝ) ≤ 1 / 2 :=
        one_div_le_one_div_of_le (by norm_num) (by exact_mod_cast hm2)
      have h2 : (1 : ℝ) / (n : ℝ) ≤ 1 / 3 :=
        one_div_le_one_div_of_le (by norm_num) (by exact_mod_cast hn3)
      linarith
    · have h1 : (1 : ℝ) / (m : ℝ) ≤ 1 / 3 :=
        one_div_le_one_div_of_le (by norm_num) (by exact_mod_cast hm3)
      have h2 : (1 : ℝ) / (n : ℝ) ≤ 1 / 2 :=
        one_div_le_one_div_of_le (by norm_num) (by exact_mod_cast hn2)
      linarith
  have hxy_le : (x : ℝ) * (y : ℝ) ≤ ((d * C : ℕ) : ℝ) ^ (5 / 6 : ℝ) := by
    calc
      (x : ℝ) * (y : ℝ)
          ≤ ((d * C : ℕ) : ℝ) ^ ((1 : ℝ) / (n : ℝ)) * ((d * C : ℕ) : ℝ) ^ ((1 : ℝ) / (m : ℝ)) :=
        mul_le_mul hx_le hy_le (Nat.cast_nonneg y) (Real.rpow_nonneg hdC_pos.le _)
      _ = ((d * C : ℕ) : ℝ) ^ ((1 : ℝ) / (m : ℝ) + (1 : ℝ) / (n : ℝ)) := by
        rw [← Real.rpow_add hdC_pos, add_comm]
      _ ≤ ((d * C : ℕ) : ℝ) ^ (5 / 6 : ℝ) :=
        Real.rpow_le_rpow_of_exponent_le hdC_ge_one hinv_sum
  have hrad_real : (((A * B * C).primeFactors.prod id : ℕ) : ℝ) ≤
      ((a * b * c : ℕ) : ℝ) * ((d * C : ℕ) : ℝ) ^ (5 / 6 : ℝ) := by
    calc
      (((A * B * C).primeFactors.prod id : ℕ) : ℝ) ≤ ((a * b * c * x * y : ℕ) : ℝ) := by
        exact_mod_cast hrad_le_nat
      _ = ((a * b * c : ℕ) : ℝ) * ((x : ℝ) * (y : ℝ)) := by push_cast; ring
      _ ≤ ((a * b * c : ℕ) : ℝ) * ((d * C : ℕ) : ℝ) ^ (5 / 6 : ℝ) := by gcongr
  have hC_lt_prod : (C : ℝ) < Bconst * (C : ℝ) ^ (11 / 12 : ℝ) := by
    have h1 : (C : ℝ) < K * (((A * B * C).primeFactors.prod id : ℕ) : ℝ) ^ (11 / 10 : ℝ) := by
      have : (1 : ℝ) + 1 / 10 = 11 / 10 := by norm_num
      rwa [this] at habc_ineq
    have hrnn : (0 : ℝ) ≤ ((A * B * C).primeFactors.prod id : ℕ) := Nat.cast_nonneg _
    have h2 : K * (((A * B * C).primeFactors.prod id : ℕ) : ℝ) ^ (11 / 10 : ℝ) ≤
        K' * (((a * b * c : ℕ) : ℝ) * ((d * C : ℕ) : ℝ) ^ (5 / 6 : ℝ)) ^ (11 / 10 : ℝ) :=
      le_trans (mul_le_mul_of_nonneg_right (le_max_left K 1) (Real.rpow_nonneg hrnn _))
        (mul_le_mul_of_nonneg_left (Real.rpow_le_rpow hrnn hrad_real (by norm_num)) hK'pos.le)
    have h3 : K' * (((a * b * c : ℕ) : ℝ) * ((d * C : ℕ) : ℝ) ^ (5 / 6 : ℝ)) ^ (11 / 10 : ℝ) ≤
        Bconst * (C : ℝ) ^ (11 / 12 : ℝ) := by
      rw [Real.mul_rpow (Nat.cast_nonneg _) (Real.rpow_nonneg hdC_pos.le _),
        ← Real.rpow_mul hdC_pos.le]
      have hexp : (5 / 6 : ℝ) * (11 / 10 : ℝ) = 11 / 12 := by norm_num
      rw [hexp]
      have hdC_cast : ((d * C : ℕ) : ℝ) = (d : ℝ) * (C : ℝ) := by push_cast; rfl
      rw [hdC_cast, Real.mul_rpow (Nat.cast_nonneg d) (Nat.cast_nonneg C)]
      have hd_rpow : (d : ℝ) ^ (11 / 12 : ℝ) ≤ (c : ℝ) ^ (11 / 12 : ℝ) :=
        Real.rpow_le_rpow (Nat.cast_nonneg d) (by exact_mod_cast hd_le_c) (by norm_num)
      dsimp only [Bconst]
      calc
        K' * (((a * b * c : ℕ) : ℝ) ^ (11 / 10 : ℝ) *
            ((d : ℝ) ^ (11 / 12 : ℝ) * (C : ℝ) ^ (11 / 12 : ℝ)))
            = K' * ((a * b * c : ℕ) : ℝ) ^ (11 / 10 : ℝ) * (d : ℝ) ^ (11 / 12 : ℝ) *
                (C : ℝ) ^ (11 / 12 : ℝ) := by ring
        _ ≤ K' * ((a * b * c : ℕ) : ℝ) ^ (11 / 10 : ℝ) * (c : ℝ) ^ (11 / 12 : ℝ) *
                (C : ℝ) ^ (11 / 12 : ℝ) := by gcongr
    linarith [h1, h2, h3]
  have hC_real_pos : (0 : ℝ) < (C : ℝ) := Nat.cast_pos.mpr hCpos
  have hC12 : (C : ℝ) ^ (1 / 12 : ℝ) < Bconst := by
    have hm : (C : ℝ) ^ (1 / 12 : ℝ) * (C : ℝ) ^ (11 / 12 : ℝ) < Bconst * (C : ℝ) ^ (11 / 12 : ℝ) := by
      rw [← Real.rpow_add hC_real_pos, show (1 / 12 : ℝ) + 11 / 12 = 1 by norm_num, Real.rpow_one]
      exact hC_lt_prod
    exact lt_of_mul_lt_mul_right hm (Real.rpow_pos_of_pos hC_real_pos _).le
  have hC_lt_B12 : (C : ℝ) < Bconst ^ 12 := by
    have h12 := pow_lt_pow_left₀ hC12 (Real.rpow_pos_of_pos hC_real_pos _).le (by norm_num : 12 ≠ 0)
    have hpow12 : ((C : ℝ) ^ (1 / 12 : ℝ)) ^ (12 : ℕ) = (C : ℝ) := by
      rw [← Real.rpow_natCast _ 12, ← Real.rpow_mul hC_real_pos.le]; norm_num
    rwa [hpow12] at h12
  have hC_lt_M : C < M := Nat.cast_lt.mp (lt_trans hC_lt_B12 hM)
  have hax_le_L : a * x ^ n ≤ L := by rw [← hC_mul]; exact Nat.mul_le_mul hd_le_c hC_lt_M.le
  have hby_le_L : b * y ^ m ≤ L := by omega
  have hxn_le_L : x ^ n ≤ L := le_trans (Nat.le_mul_of_pos_left _ ha) hax_le_L
  have hym_le_L : y ^ m ≤ L := le_trans (Nat.le_mul_of_pos_left _ hb) hby_le_L
  exact ⟨le_trans (Nat.le_self_pow (by omega) x) hxn_le_L,
    le_trans (Nat.le_self_pow (by omega) y) hym_le_L,
    le_trans (le_of_lt Nat.lt_two_pow_self)
      (le_trans (Nat.pow_le_pow_left (by omega : 2 ≤ y) m) hym_le_L),
    le_trans (le_of_lt Nat.lt_two_pow_self)
      (le_trans (Nat.pow_le_pow_left (by omega : 2 ≤ x) n) hxn_le_L)⟩

end Catalan

/-  ## Lebesgue-Nagell equation -/

namespace LebesgueNagell

/--
**Lebesgue-Nagell Equation Conjecture**

For any odd prime $p$, the only integer solutions $(x, y)$ to the equation $x^2 - 2 = y^p$
are $(x, y) = (\pm 1, -1)$.

*Reference:* Ethan Katz and Kyle Pratt, "On the Lebesgue-Nagell equation $x^2 - 2 = y^p$",
[arXiv:2507.12397](https://arxiv.org/abs/2507.12397)
-/
@[category research open, AMS 11]
theorem lebesgue_nagell (p : ℕ) (hp : p.Prime) (hodd : Odd p) (x y : ℤ) :
    x ^ 2 - 2 = y ^ p ↔ (x = 1 ∨ x = -1) ∧ y = -1 := by
  sorry

/-- The pair $(1, -1)$ is a solution to $x^2 - 2 = y^p$ for any odd $p$. -/
@[category test, AMS 11]
theorem lebesgue_nagell_solution_pos_one (p : ℕ) (hodd : Odd p) :
    (1 : ℤ) ^ 2 - 2 = (-1 : ℤ) ^ p := by
  simp [hodd.neg_one_pow]

/-- The pair $(-1, -1)$ is a solution to $x^2 - 2 = y^p$ for any odd $p$. -/
@[category test, AMS 11]
theorem lebesgue_nagell_solution_neg_one (p : ℕ) (hodd : Odd p) :
    (-1 : ℤ) ^ 2 - 2 = (-1 : ℤ) ^ p := by
  simp [hodd.neg_one_pow]

end LebesgueNagell
