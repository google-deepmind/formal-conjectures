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
# Hall's conjecture

There exists a positive number $C$ such that for any integer $x, y$ with $y^2 \ne x^3$,
$|y^2 - x^3| > C \sqrt{|x|}$.

*References:*
- [Wikipedia](https://en.wikipedia.org/wiki/Hall%27s_conjecture)
- L. Danilov, *The Diophantine equation $x^3 - y^2 = k$ and Hall's conjecture*, Mathematical notes of the Academy of Sciences of the USSR 32 (1982): 617-618
-/

@[expose] public section

open Real

namespace Hall

def HallIneq (C : ℝ) (e : ℝ) : Prop :=
  ∀ x y : ℤ, y ^ 2 ≠ x ^ 3 → |y ^ 2 - x ^ 3| > C * (|x| : ℝ) ^ e

def HallConjectureExp (e : ℝ) : Prop := ∃ C : ℝ, C > 0 ∧ HallIneq C e


/--
Original Hall's conjecture with exponent $1/2$.
-/
@[category research open, AMS 11]
theorem hall_conjecture : HallConjectureExp 2⁻¹ := by
  sorry

/--
Elkies' example $(x, y) = (5853886516781223, 447884928428402042307918)$ shows that such $C$ must be
less than $0.0215$. Note that simple `linarith` does not work here.
-/
@[category test, AMS 11]
theorem elkies_bound (C : ℝ) : HallIneq C 2⁻¹ → C < 0.0215 := by
  intro h
  by_cases hC : C ≤ 0
  · linarith
  · rw [HallIneq] at h
    specialize h 5853886516781223 447884928428402042307918
    simp at h
    have h1 : 76510695 < (5853886516781223 : ℝ) ^ (2 : ℝ)⁻¹ := by
      norm_num
      rw [← sqrt_eq_rpow]
      refine lt_sqrt_of_sq_lt ?_
      norm_num
    have h2 : C * 76510695 < 1641843 := by
      nlinarith
    linarith

/--
Danilov proved that one cannot replace the exponent $1/2$ with larger number.
In other words, for any $\delta > 0$, there is no positive constant $C$ such that
$|y^2 - x^3| > C |x| ^ {1/2 + \delta}$ for all integers $x, y$ with $y^2 \ne x^3$.
-/
@[category research solved, AMS 11, formal_proof using lean4 at
  "https://palomar-registry.org/entry.html?id=PALOMAR-2026-12-18-000154"]
theorem danilov (δ : ℝ) (h : δ > 0) : ¬ HallConjectureExp (2⁻¹ + δ) := by sorry

/--
Weak form of Hall's conjecture: relax the exponent from $1/2$ to $1/2 - \varepsilon$.

The weak form holds: Høystad gave a Lean proof, registered as
[PALOMAR-2026-12-19-000152](https://palomar-registry.org/entry.html?id=PALOMAR-2026-12-19-000152).
-/
@[category research solved, AMS 11, formal_proof using lean4 at
  "https://palomar-registry.org/entry.html?id=PALOMAR-2026-12-19-000152"]
theorem weak_hall_conjecture (ε : ℝ) (hε : ε > 0) : HallConjectureExp (2⁻¹ - ε) := by
  sorry

/--
Assuming the *abc* conjecture (`ABC.abc.variants.lt_constant_mul`), the weak form of Hall's
conjecture holds: for every $\varepsilon > 0$, there exists $C > 0$ such that
$|y^2 - x^3| > C |x|^{1/2 - \varepsilon}$ for all integers $x, y$ with $y^2 \neq x^3$.
-/
@[category research solved, AMS 11]
theorem weak_hall_conjecture.variants.of_abc
    (habc : ∀ δ : ℝ, 0 < δ → ∃ K : ℝ, ∀ (a b c : ℕ), 0 < a → 0 < b → 0 < c →
      ({a, b, c} : Set ℕ).Pairwise Nat.Coprime → a + b = c →
      (c : ℝ) < K * (((a * b * c).primeFactors.prod id : ℕ) : ℝ) ^ (1 + δ))
    (ε : ℝ) (hε : ε > 0) : HallConjectureExp (2⁻¹ - ε) := by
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
  obtain ⟨δ, hδ_pos, hδ_le_eps⟩ : ∃ δ : ℝ, 0 < δ ∧ δ ≤ ε / 3 :=
    ⟨min (1 / 10 : ℝ) (ε / 3), lt_min (by norm_num) (by linarith), min_le_right _ _⟩
  have hexp_ge : (2⁻¹ - ε : ℝ) ≤ (1 - 5 * δ) / (2 * (1 + δ)) := by
    rw [le_div_iff₀ (by linarith : (0 : ℝ) < 2 * (1 + δ))]
    have h1 : 6 * δ ≤ 2 * ε := by linarith
    have h2 : 0 ≤ 2 * ε * δ := by positivity
    have h3 : (1 - 5 * δ) - (2⁻¹ - ε) * (2 * (1 + δ)) = 2 * ε - 6 * δ + 2 * ε * δ := by ring
    linarith
  obtain ⟨K, hK⟩ := habc δ hδ_pos
  obtain ⟨K', hK'_pos, hK_le⟩ : ∃ K' : ℝ, 0 < K' ∧ K ≤ K' :=
    ⟨max K 1, lt_of_lt_of_le zero_lt_one (le_max_right K 1), le_max_left K 1⟩
  obtain ⟨B, hB_eq, hB_pos⟩ : ∃ B : ℝ, B = K' * (2 : ℝ) ^ (1 + δ) ∧ 0 < B :=
    ⟨K' * (2 : ℝ) ^ (1 + δ), rfl, by positivity⟩
  obtain ⟨C₁, hC₁_eq, hC₁_pos⟩ : ∃ C₁ : ℝ, C₁ = B ^ (-(1 / (1 + δ))) ∧ 0 < C₁ :=
    ⟨B ^ (-(1 / (1 + δ))), rfl, by positivity⟩
  obtain ⟨C, hC_pos, hC_le_quarter, hC_lt_C1⟩ : ∃ C : ℝ, 0 < C ∧ C ≤ 1 / 4 ∧ C < C₁ :=
    ⟨min (1 / 4 : ℝ) (C₁ / 2), lt_min (by norm_num) (by linarith), min_le_left _ _,
      lt_of_le_of_lt (min_le_right _ _) (half_lt_self hC₁_pos)⟩
  refine ⟨C, hC_pos, ?_⟩
  intro x y hne
  rw [Int.cast_abs]
  push_cast
  by_cases hx0 : x = 0
  · subst hx0
    have hy0 : y ≠ 0 := by intro hy; apply hne; simp [hy]
    have hy2_ge_one : (1 : ℝ) ≤ |(y : ℝ) ^ 2| := by
      have habs : (1 : ℤ) ≤ |y| := Int.one_le_abs hy0
      have hsq : (1 : ℤ) ≤ y ^ 2 := by nlinarith [sq_abs y]
      have h1 : (1 : ℝ) ≤ ((y ^ 2 : ℤ) : ℝ) := by exact_mod_cast hsq
      rw [abs_of_nonneg (by positivity)]
      simpa using h1
    have h0rpow : (0 : ℝ) ^ (2⁻¹ - ε) ≤ 1 := by
      by_cases he0 : (2⁻¹ - ε : ℝ) = 0
      · simp [he0]
      · simp [Real.zero_rpow he0]
    have hcast : |(y : ℝ) ^ 2 - (0 : ℝ) ^ 3| = |(y : ℝ) ^ 2| := by ring_nf
    simp only [Int.cast_zero, abs_zero]
    rw [hcast]
    nlinarith
  have hx_abs_ge_one : (1 : ℝ) ≤ |(x : ℝ)| := by
    have : (1 : ℤ) ≤ |x| := Int.one_le_abs hx0
    exact_mod_cast this
  have hx_abs_pos : (0 : ℝ) < |(x : ℝ)| := lt_of_lt_of_le zero_lt_one hx_abs_ge_one
  have hrpow_le_cube : |(x : ℝ)| ^ (2⁻¹ - ε) ≤ |(x : ℝ)| ^ (3 : ℕ) := by
    rw [← Real.rpow_natCast |(x : ℝ)| 3]
    exact Real.rpow_le_rpow_of_exponent_le hx_abs_ge_one (by norm_num; linarith)
  by_cases hx_neg : x < 0
  · have hdiff_ge : |(x : ℝ)| ^ (3 : ℕ) ≤ |(y : ℝ) ^ 2 - (x : ℝ) ^ 3| := by
      have hxr : (x : ℝ) < 0 := by exact_mod_cast hx_neg
      have habsx : |(x : ℝ)| = -(x : ℝ) := abs_of_neg hxr
      have hx2 : (0 : ℝ) < (x : ℝ) ^ 2 := sq_pos_of_neg hxr
      have hx3 : (x : ℝ) ^ 3 < 0 := by nlinarith
      have hy2_nn : (0 : ℝ) ≤ (y : ℝ) ^ 2 := sq_nonneg _
      have hpos_diff : (0 : ℝ) ≤ (y : ℝ) ^ 2 - (x : ℝ) ^ 3 := by linarith
      rw [abs_of_nonneg hpos_diff, habsx]
      have : (-(x : ℝ)) ^ (3 : ℕ) = -((x : ℝ) ^ (3 : ℕ)) := by ring
      linarith
    have hpow_pos : (0 : ℝ) < |(x : ℝ)| ^ (3 : ℕ) := pow_pos hx_abs_pos 3
    nlinarith
  have hx_pos_int : 0 < x := by omega
  let X : ℕ := x.natAbs
  let Y : ℕ := y.natAbs
  let Knat : ℕ := (y ^ 2 - x ^ 3).natAbs
  have hX_cast : (X : ℝ) = |(x : ℝ)| := by rw [Nat.cast_natAbs, Int.cast_abs]
  have hX_pos : 0 < X := Int.natAbs_pos.mpr hx0
  have hX_ge_one : (1 : ℝ) ≤ (X : ℝ) := by exact_mod_cast hX_pos
  have hKnat_pos : 0 < Knat := Int.natAbs_pos.mpr (sub_ne_zero.mpr hne)
  have hKnat_cast : (Knat : ℝ) = |(y : ℝ) ^ 2 - (x : ℝ) ^ 3| := by
    rw [Nat.cast_natAbs, Int.cast_abs]; push_cast; rfl
  by_cases hbig : X ^ 3 ≤ 2 * Knat
  · have h1 : ((X : ℝ) ^ (3 : ℕ)) ≤ 2 * (Knat : ℝ) := by exact_mod_cast hbig
    have hpow_pos : (0 : ℝ) < |(x : ℝ)| ^ (3 : ℕ) := pow_pos hx_abs_pos 3
    rw [hX_cast] at h1
    rw [← hKnat_cast]
    nlinarith
  push Not at hbig
  have hX3_eq : (X : ℤ) ^ 3 = x ^ 3 := by
    have : (X : ℤ) = x := Int.natAbs_of_nonneg (le_of_lt hx_pos_int)
    rw [this]
  have hY2_eq : (Y : ℤ) ^ 2 = y ^ 2 := by simp [Y]
  have hY_pos : 0 < Y := by
    by_contra hY0
    have hYeq : Y = 0 := by omega
    have hKeq : Knat = X ^ 3 := by
      have : y ^ 2 - x ^ 3 = -((X : ℤ) ^ 3) := by rw [← hY2_eq, ← hX3_eq, hYeq]; ring
      rw [show Knat = (y ^ 2 - x ^ 3).natAbs from rfl, this, Int.natAbs_neg]
      exact_mod_cast Int.natAbs_pow (X : ℤ) 3
    omega
  have hY2_lt : Y ^ 2 < 4 * X ^ 3 := by
    have hdiff : ((Y : ℤ) ^ 2 - (X : ℤ) ^ 3).natAbs = Knat := by rw [hY2_eq, hX3_eq]
    have hle_abs : (Y : ℤ) ^ 2 - (X : ℤ) ^ 3 ≤ (Knat : ℤ) := by
      rw [← hdiff]; exact Int.le_natAbs
    have h2 : 2 * (Knat : ℤ) < (X : ℤ) ^ 3 := by exact_mod_cast hbig
    have h3 : (Y : ℤ) ^ 2 < 4 * (X : ℤ) ^ 3 := by
      have : (0 : ℤ) < (X : ℤ) ^ 3 := by positivity
      linarith
    exact_mod_cast h3
  let d : ℕ := Nat.gcd (X ^ 3) (Y ^ 2)
  have hd_pos : 0 < d := Nat.gcd_pos_of_pos_left _ (pow_pos hX_pos 3)
  have hd_X3 : d ∣ X ^ 3 := Nat.gcd_dvd_left _ _
  have hd_Y2 : d ∣ Y ^ 2 := Nat.gcd_dvd_right _ _
  have hd_Knat : d ∣ Knat := by
    have h1 : (d : ℤ) ∣ (X : ℤ) ^ 3 := by exact_mod_cast hd_X3
    have h2 : (d : ℤ) ∣ (Y : ℤ) ^ 2 := by exact_mod_cast hd_Y2
    have h3 : (d : ℤ) ∣ y ^ 2 - x ^ 3 := by rw [← hY2_eq, ← hX3_eq]; exact dvd_sub h2 h1
    exact Int.ofNat_dvd_left.mp h3
  let A : ℕ := X ^ 3 / d
  let B' : ℕ := Y ^ 2 / d
  let E : ℕ := Knat / d
  have hA_mul : d * A = X ^ 3 := Nat.mul_div_cancel' hd_X3
  have hB'_mul : d * B' = Y ^ 2 := Nat.mul_div_cancel' hd_Y2
  have hE_mul : d * E = Knat := Nat.mul_div_cancel' hd_Knat
  have hA_pos : 0 < A := by have : 0 < X ^ 3 := pow_pos hX_pos 3; nlinarith
  have hB'_pos : 0 < B' := by have : 0 < Y ^ 2 := pow_pos hY_pos 2; nlinarith
  have hE_pos : 0 < E := by nlinarith
  have hcop_AB' : Nat.Coprime A B' := Nat.coprime_div_gcd_div_gcd hd_pos
  have hrad_le : (A * B' * E).primeFactors.prod id ≤ X * Y * E := by
    have hpos : 0 < X * Y * E := by positivity
    refine hrad_le_of_prime hpos fun p hp hpdvd => ?_
    have hdiv : A * B' * E ∣ X ^ 3 * Y ^ 2 * E := by
      have h1 : A ∣ X ^ 3 := ⟨d, by linarith⟩
      have h2 : B' ∣ Y ^ 2 := ⟨d, by linarith⟩
      exact mul_dvd_mul (mul_dvd_mul h1 h2) dvd_rfl
    have hp' : p ∣ X ^ 3 * Y ^ 2 * E := dvd_trans hpdvd hdiv
    rcases hp.dvd_mul.mp hp' with hXY | hE
    · rcases hp.dvd_mul.mp hXY with hX3 | hY2
      · exact dvd_trans (hp.dvd_of_dvd_pow hX3) ⟨Y * E, by ring⟩
      · exact dvd_trans (hp.dvd_of_dvd_pow hY2) ⟨X * E, by ring⟩
    · exact dvd_trans hE ⟨X * Y, by ring⟩
  have hA_lt_abc : (A : ℝ) < K' * ((X * Y * E : ℕ) : ℝ) ^ (1 + δ) := by
    have hcases : X ^ 3 + Knat = Y ^ 2 ∨ Y ^ 2 + Knat = X ^ 3 := by
      have hdiff : ((Y : ℤ) ^ 2 - (X : ℤ) ^ 3).natAbs = Knat := by rw [hY2_eq, hX3_eq]
      by_cases hle : X ^ 3 ≤ Y ^ 2
      · left
        have hle_z : (X : ℤ) ^ 3 ≤ (Y : ℤ) ^ 2 := by exact_mod_cast hle
        have hsub : (Y : ℤ) ^ 2 - (X : ℤ) ^ 3 = (Knat : ℤ) := by
          rw [← hdiff]; exact (Int.natAbs_of_nonneg (by linarith)).symm
        have hsum_z : ((X ^ 3 + Knat : ℕ) : ℤ) = ((Y ^ 2 : ℕ) : ℤ) := by push_cast; linarith
        exact Int.ofNat.inj hsum_z
      · right
        have hlt_z : (Y : ℤ) ^ 2 < (X : ℤ) ^ 3 := by
          have : Y ^ 2 < X ^ 3 := by omega
          exact_mod_cast this
        have hsub : (X : ℤ) ^ 3 - (Y : ℤ) ^ 2 = (Knat : ℤ) := by
          have h1 : (Knat : ℤ) = ((X : ℤ) ^ 3 - (Y : ℤ) ^ 2).natAbs := by
            rw [← hdiff, ← Int.natAbs_neg]; ring_nf
          rw [h1]; exact (Int.natAbs_of_nonneg (by linarith)).symm
        have hsum_z : ((Y ^ 2 + Knat : ℕ) : ℤ) = ((X ^ 3 : ℕ) : ℤ) := by push_cast; linarith
        exact Int.ofNat.inj hsum_z
    rcases hcases with hadd1 | hadd2
    · have hAE : A + E = B' := by
        apply Nat.eq_of_mul_eq_mul_left hd_pos
        rw [mul_add, hA_mul, hE_mul, hB'_mul, hadd1]
      have hcop_AE : Nat.Coprime A E :=
        Nat.coprime_self_add_right.mp (hAE.symm ▸ hcop_AB')
      have habc1 := hK A E B' hA_pos hE_pos hB'_pos (hpair_add hcop_AE hAE) hAE
      have hrad_eq : A * E * B' = A * B' * E := by ring
      rw [hrad_eq] at habc1
      have hA_le_B' : (A : ℝ) ≤ (B' : ℝ) := by exact_mod_cast (show A ≤ B' by omega)
      have hrad_r : (((A * B' * E).primeFactors.prod id : ℕ) : ℝ) ^ (1 + δ) ≤
          ((X * Y * E : ℕ) : ℝ) ^ (1 + δ) :=
        Real.rpow_le_rpow (Nat.cast_nonneg _) (by exact_mod_cast hrad_le) (by linarith)
      calc (A : ℝ) ≤ (B' : ℝ) := hA_le_B'
        _ < K * (((A * B' * E).primeFactors.prod id : ℕ) : ℝ) ^ (1 + δ) := habc1
        _ ≤ K' * (((A * B' * E).primeFactors.prod id : ℕ) : ℝ) ^ (1 + δ) := by gcongr
        _ ≤ K' * ((X * Y * E : ℕ) : ℝ) ^ (1 + δ) := by gcongr
    · have hBE : B' + E = A := by
        apply Nat.eq_of_mul_eq_mul_left hd_pos
        rw [mul_add, hB'_mul, hE_mul, hA_mul, hadd2]
      have hcop_BE : Nat.Coprime B' E :=
        Nat.coprime_self_add_right.mp (hBE.symm ▸ hcop_AB'.symm)
      have habc2 := hK B' E A hB'_pos hE_pos hA_pos (hpair_add hcop_BE hBE) hBE
      have hrad_eq : B' * E * A = A * B' * E := by ring
      rw [hrad_eq] at habc2
      have hrad_r : (((A * B' * E).primeFactors.prod id : ℕ) : ℝ) ^ (1 + δ) ≤
          ((X * Y * E : ℕ) : ℝ) ^ (1 + δ) :=
        Real.rpow_le_rpow (Nat.cast_nonneg _) (by exact_mod_cast hrad_le) (by linarith)
      calc (A : ℝ) < K * (((A * B' * E).primeFactors.prod id : ℕ) : ℝ) ^ (1 + δ) := habc2
        _ ≤ K' * (((A * B' * E).primeFactors.prod id : ℕ) : ℝ) ^ (1 + δ) := by gcongr
        _ ≤ K' * ((X * Y * E : ℕ) : ℝ) ^ (1 + δ) := by gcongr
  have hX3_lt : (X : ℝ) ^ (3 : ℕ) < K' * ((X : ℝ) * (Y : ℝ) * (Knat : ℝ)) ^ (1 + δ) := by
    have hd_r_pos : (0 : ℝ) < (d : ℝ) := Nat.cast_pos.mpr hd_pos
    have hd_r_ge_one : (1 : ℝ) ≤ (d : ℝ) := by exact_mod_cast hd_pos
    have hE_eq : (E : ℝ) = (Knat : ℝ) / (d : ℝ) := by
      have : (d : ℝ) * (E : ℝ) = (Knat : ℝ) := by exact_mod_cast hE_mul
      field_simp [hd_r_pos.ne']; linarith
    have hmul_lt : (d : ℝ) * (A : ℝ) < (d : ℝ) * (K' * ((X * Y * E : ℕ) : ℝ) ^ (1 + δ)) :=
      mul_lt_mul_of_pos_left hA_lt_abc hd_r_pos
    have hdA_eq : (d : ℝ) * (A : ℝ) = (X : ℝ) ^ (3 : ℕ) := by exact_mod_cast hA_mul
    rw [hdA_eq] at hmul_lt
    have hXYE_cast : ((X * Y * E : ℕ) : ℝ) = ((X : ℝ) * (Y : ℝ) * (Knat : ℝ)) / (d : ℝ) := by
      push_cast; rw [hE_eq]; ring
    rw [hXYE_cast, Real.div_rpow (by positivity) hd_r_pos.le] at hmul_lt
    have hd_pow_ge : (d : ℝ) ≤ (d : ℝ) ^ (1 + δ) := by
      calc (d : ℝ) = (d : ℝ) ^ (1 : ℝ) := (Real.rpow_one _).symm
        _ ≤ (d : ℝ) ^ (1 + δ) := Real.rpow_le_rpow_of_exponent_le hd_r_ge_one (by linarith)
    have hfrac_le : (d : ℝ) / (d : ℝ) ^ (1 + δ) ≤ 1 :=
      (div_le_one (Real.rpow_pos_of_pos hd_r_pos _)).mpr hd_pow_ge
    calc (X : ℝ) ^ (3 : ℕ)
        < (d : ℝ) * (K' * (((X : ℝ) * (Y : ℝ) * (Knat : ℝ)) ^ (1 + δ) / (d : ℝ) ^ (1 + δ))) := hmul_lt
      _ = ((d : ℝ) / (d : ℝ) ^ (1 + δ)) * (K' * ((X : ℝ) * (Y : ℝ) * (Knat : ℝ)) ^ (1 + δ)) := by ring
      _ ≤ 1 * (K' * ((X : ℝ) * (Y : ℝ) * (Knat : ℝ)) ^ (1 + δ)) := by gcongr
      _ = K' * ((X : ℝ) * (Y : ℝ) * (Knat : ℝ)) ^ (1 + δ) := one_mul _
  have hY_lt : (Y : ℝ) < 2 * (X : ℝ) ^ (3 / 2 : ℝ) := by
    have hY2_r : (Y : ℝ) ^ (2 : ℕ) < 4 * (X : ℝ) ^ (3 : ℕ) := by exact_mod_cast hY2_lt
    have hR_pos : (0 : ℝ) < 2 * (X : ℝ) ^ (3 / 2 : ℝ) := by positivity
    have hY_nn : (0 : ℝ) ≤ (Y : ℝ) := Nat.cast_nonneg Y
    have hsq : (2 * (X : ℝ) ^ (3 / 2 : ℝ)) ^ (2 : ℕ) = 4 * (X : ℝ) ^ (3 : ℕ) := by
      rw [mul_pow, show (2 : ℝ) ^ (2 : ℕ) = 4 by norm_num,
          ← Real.rpow_natCast ((X : ℝ) ^ (3 / 2 : ℝ)) 2, ← Real.rpow_mul (Nat.cast_nonneg X)]
      have h3 : (3 / 2 : ℝ) * (2 : ℕ) = (3 : ℕ) := by norm_num
      rw [h3, Real.rpow_natCast]
    nlinarith only [hY2_r, hsq, hR_pos, hY_nn]
  have hXY_lt : (X : ℝ) * (Y : ℝ) < 2 * (X : ℝ) ^ (5 / 2 : ℝ) := by
    have hX_r_pos : (0 : ℝ) < (X : ℝ) := Nat.cast_pos.mpr hX_pos
    have h1 : (X : ℝ) * (Y : ℝ) < (X : ℝ) * (2 * (X : ℝ) ^ (3 / 2 : ℝ)) :=
      mul_lt_mul_of_pos_left hY_lt hX_r_pos
    have h2 : (X : ℝ) * (2 * (X : ℝ) ^ (3 / 2 : ℝ)) = 2 * (X : ℝ) ^ (5 / 2 : ℝ) := by
      have : (X : ℝ) * (X : ℝ) ^ (3 / 2 : ℝ) = (X : ℝ) ^ (5 / 2 : ℝ) := by
        calc (X : ℝ) * (X : ℝ) ^ (3 / 2 : ℝ)
            = (X : ℝ) ^ (1 : ℝ) * (X : ℝ) ^ (3 / 2 : ℝ) := by rw [Real.rpow_one]
          _ = (X : ℝ) ^ ((1 : ℝ) + 3 / 2) := (Real.rpow_add hX_r_pos _ _).symm
          _ = (X : ℝ) ^ (5 / 2 : ℝ) := by norm_num
      linarith only [this]
    linarith only [h1, h2]
  have hX_r_pos : (0 : ℝ) < (X : ℝ) := Nat.cast_pos.mpr hX_pos
  have hKnat_r_pos : (0 : ℝ) < (Knat : ℝ) := Nat.cast_pos.mpr hKnat_pos
  have hX3_lt2 : (X : ℝ) ^ (3 : ℕ) < B * (X : ℝ) ^ ((5 / 2 : ℝ) * (1 + δ)) * (Knat : ℝ) ^ (1 + δ) := by
    have hprod_lt : (X : ℝ) * (Y : ℝ) * (Knat : ℝ) < 2 * (X : ℝ) ^ (5 / 2 : ℝ) * (Knat : ℝ) :=
      mul_lt_mul_of_pos_right hXY_lt hKnat_r_pos
    have hrpow_lt : ((X : ℝ) * (Y : ℝ) * (Knat : ℝ)) ^ (1 + δ) <
        (2 * (X : ℝ) ^ (5 / 2 : ℝ) * (Knat : ℝ)) ^ (1 + δ) :=
      Real.rpow_lt_rpow (by positivity) hprod_lt (by linarith)
    have hsplit : (2 * (X : ℝ) ^ (5 / 2 : ℝ) * (Knat : ℝ)) ^ (1 + δ) =
        (2 : ℝ) ^ (1 + δ) * (X : ℝ) ^ ((5 / 2 : ℝ) * (1 + δ)) * (Knat : ℝ) ^ (1 + δ) := by
      rw [Real.mul_rpow (by positivity) hKnat_r_pos.le,
          Real.mul_rpow (by norm_num) (Real.rpow_nonneg (Nat.cast_nonneg X) _),
          ← Real.rpow_mul (Nat.cast_nonneg X)]
    calc (X : ℝ) ^ (3 : ℕ)
        < K' * ((X : ℝ) * (Y : ℝ) * (Knat : ℝ)) ^ (1 + δ) := hX3_lt
      _ < K' * (2 * (X : ℝ) ^ (5 / 2 : ℝ) * (Knat : ℝ)) ^ (1 + δ) :=
          mul_lt_mul_of_pos_left hrpow_lt hK'_pos
      _ = B * (X : ℝ) ^ ((5 / 2 : ℝ) * (1 + δ)) * (Knat : ℝ) ^ (1 + δ) := by
          rw [hsplit, hB_eq]; ring
  have hpow_lower : B⁻¹ * (X : ℝ) ^ ((1 - 5 * δ) / 2) < (Knat : ℝ) ^ (1 + δ) := by
    have hX_exp_pos : (0 : ℝ) < (X : ℝ) ^ ((5 / 2 : ℝ) * (1 + δ)) := Real.rpow_pos_of_pos hX_r_pos _
    have hX3_split : (X : ℝ) ^ (3 : ℕ) = (X : ℝ) ^ ((5 / 2 : ℝ) * (1 + δ)) * (X : ℝ) ^ ((1 - 5 * δ) / 2) := by
      rw [← Real.rpow_add hX_r_pos, ← Real.rpow_natCast (X : ℝ) 3]; congr 1; ring
    have hlt' : (X : ℝ) ^ ((1 - 5 * δ) / 2) < B * (Knat : ℝ) ^ (1 + δ) := by
      have hmul : (X : ℝ) ^ ((5 / 2 : ℝ) * (1 + δ)) * (X : ℝ) ^ ((1 - 5 * δ) / 2) <
          (X : ℝ) ^ ((5 / 2 : ℝ) * (1 + δ)) * (B * (Knat : ℝ) ^ (1 + δ)) := by
        rw [← hX3_split]; linarith only [hX3_lt2]
      exact lt_of_mul_lt_mul_left hmul hX_exp_pos.le
    calc B⁻¹ * (X : ℝ) ^ ((1 - 5 * δ) / 2)
        < B⁻¹ * (B * (Knat : ℝ) ^ (1 + δ)) := mul_lt_mul_of_pos_left hlt' (inv_pos.mpr hB_pos)
      _ = (Knat : ℝ) ^ (1 + δ) := by field_simp [hB_pos.ne']
  have hinv_pos : (0 : ℝ) < 1 / (1 + δ) := by positivity
  have hKnat_gt_C1 : C₁ * (X : ℝ) ^ ((1 - 5 * δ) / (2 * (1 + δ))) < (Knat : ℝ) := by
    have h1 := Real.rpow_lt_rpow (by positivity) hpow_lower hinv_pos
    rw [Real.mul_rpow (inv_nonneg.mpr hB_pos.le) (Real.rpow_nonneg hX_r_pos.le _),
        ← Real.rpow_mul hX_r_pos.le, ← Real.rpow_mul hKnat_r_pos.le] at h1
    have hcancel : (1 + δ) * (1 / (1 + δ)) = 1 := by field_simp [show (1 + δ) ≠ 0 by linarith]
    rw [hcancel, Real.rpow_one] at h1
    have hBinv : B⁻¹ ^ (1 / (1 + δ)) = C₁ := by
      rw [hC₁_eq, Real.inv_rpow hB_pos.le, ← Real.rpow_neg hB_pos.le]
    have hexp_eq : (1 - 5 * δ) / 2 * (1 / (1 + δ)) = (1 - 5 * δ) / (2 * (1 + δ)) := by
      field_simp [show (1 + δ) ≠ 0 by linarith]
    rw [hBinv, hexp_eq] at h1
    exact h1
  have hX_pow_ge : (X : ℝ) ^ (2⁻¹ - ε) ≤ (X : ℝ) ^ ((1 - 5 * δ) / (2 * (1 + δ))) :=
    Real.rpow_le_rpow_of_exponent_le hX_ge_one hexp_ge
  have hX_e_pos : (0 : ℝ) < (X : ℝ) ^ (2⁻¹ - ε) := Real.rpow_pos_of_pos hX_r_pos _
  rw [← hKnat_cast, ← hX_cast]
  calc C * (X : ℝ) ^ (2⁻¹ - ε)
      < C₁ * (X : ℝ) ^ (2⁻¹ - ε) := mul_lt_mul_of_pos_right hC_lt_C1 hX_e_pos
    _ ≤ C₁ * (X : ℝ) ^ ((1 - 5 * δ) / (2 * (1 + δ))) := mul_le_mul_of_nonneg_left hX_pow_ge hC₁_pos.le
    _ < (Knat : ℝ) := hKnat_gt_C1

end Hall
