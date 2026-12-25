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

public import FormalConjecturesForMathlib.NumberTheory.Oeis190969.A190969ModBase

@[expose] public section

namespace A190969Mod

open Polynomial Finset A190969Mod.K7

/-! ### Part C0: `isHalfO7`, odd/even power series, `MatchesPS`, and `QuadF = K7(X)[y]` -/

/-- Elements of $\mathcal{O}_7[1/2] \subset K_7$ (only powers of $2$ in the denominator). -/
def isHalfO7 (z : K7) : Prop :=
  ∃ (k : ℕ) (a : O7), z = O7.toK7 a / (2 : K7) ^ k

lemma two_ne_zero_K7 : (2 : K7) ≠ 0 := by
  intro h; have := congrArg QuadNeg7.re h; simp at this

lemma isHalfO7_of_O7 (a : O7) : isHalfO7 (O7.toK7 a) :=
  ⟨0, a, by simp⟩

lemma isHalfO7_zero : isHalfO7 0 := by
  simpa using isHalfO7_of_O7 0

lemma isHalfO7_one : isHalfO7 1 := by
  simpa using isHalfO7_of_O7 1

lemma isHalfO7_natCast (n : ℕ) : isHalfO7 (n : K7) := by
  simpa using isHalfO7_of_O7 (n : O7)

lemma isHalfO7_intCast (n : ℤ) : isHalfO7 (n : K7) := by
  simpa using isHalfO7_of_O7 (n : O7)

lemma isHalfO7_neg {z : K7} (hz : isHalfO7 z) : isHalfO7 (-z) := by
  rcases hz with ⟨k, a, rfl⟩
  exact ⟨k, -a, by simp [neg_div]⟩

lemma isHalfO7_add {z1 z2 : K7} (h1 : isHalfO7 z1) (h2 : isHalfO7 z2) :
    isHalfO7 (z1 + z2) := by
  rcases h1 with ⟨k1, a1, rfl⟩
  rcases h2 with ⟨k2, a2, rfl⟩
  refine ⟨k1 + k2, a1 * (2 : O7) ^ k2 + a2 * (2 : O7) ^ k1, ?_⟩
  have h2ne : (2 : K7) ≠ 0 := two_ne_zero_K7
  have h2k : ∀ k : ℕ, O7.toK7 ((2 : O7) ^ k) = (2 : K7) ^ k := by
    intro k; rw [map_pow, map_ofNat]
  simp only [map_add, map_mul, h2k, pow_add]
  field_simp [h2ne]

lemma isHalfO7_sub {z1 z2 : K7} (h1 : isHalfO7 z1) (h2 : isHalfO7 z2) :
    isHalfO7 (z1 - z2) := by
  rw [sub_eq_add_neg]; exact isHalfO7_add h1 (isHalfO7_neg h2)

lemma isHalfO7_mul {z1 z2 : K7} (h1 : isHalfO7 z1) (h2 : isHalfO7 z2) :
    isHalfO7 (z1 * z2) := by
  rcases h1 with ⟨k1, a1, rfl⟩
  rcases h2 with ⟨k2, a2, rfl⟩
  refine ⟨k1 + k2, a1 * a2, ?_⟩
  simp only [map_mul, pow_add]; ring

lemma isHalfO7_pow {z : K7} (hz : isHalfO7 z) (n : ℕ) : isHalfO7 (z ^ n) := by
  induction n with
  | zero => simpa using isHalfO7_one
  | succ n ih => rw [pow_succ]; exact isHalfO7_mul ih hz

lemma isHalfO7_sum {ι : Type*} (s : Finset ι) (f : ι → K7)
    (hf : ∀ i ∈ s, isHalfO7 (f i)) : isHalfO7 (∑ i ∈ s, f i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using isHalfO7_zero
  | insert a s ha ih =>
    rw [Finset.sum_insert ha]
    exact isHalfO7_add (hf a (Finset.mem_insert_self a s))
      (ih (fun i hi => hf i (Finset.mem_insert_of_mem hi)))

lemma isHalfO7_piK7 : isHalfO7 piK7 := by
  refine ⟨0, ⟨0, 1⟩, ?_⟩
  simp only [pow_zero, div_one]
  ext <;> simp [O7.toK7, piK7]

lemma isHalfO7_suK7 : isHalfO7 suK7 := by
  refine ⟨2, ⟨-2, 1⟩, ?_⟩
  rw [eq_div_iff (pow_ne_zero 2 two_ne_zero_K7)]
  ext <;> simp [O7.toK7, suK7] <;> norm_num

lemma isHalfO7_uK7 : isHalfO7 uK7 := by
  rw [← suK7_sq]; exact isHalfO7_pow isHalfO7_suK7 2

lemma isHalfO7_tAlphaK7 : isHalfO7 tAlphaK7 := by
  refine ⟨3, ⟨6, 3⟩, ?_⟩
  rw [eq_div_iff (pow_ne_zero 3 two_ne_zero_K7)]
  ext <;> simp [O7.toK7, tAlphaK7] <;> norm_num

lemma isHalfO7_Acoeff (n : ℕ) : isHalfO7 (Acoeff n) := by
  unfold Acoeff
  apply isHalfO7_mul (isHalfO7_pow isHalfO7_suK7 n)
  unfold legendrePoly legendrePolyU
  have hcomp : ((∑ k ∈ Finset.range (n + 1),
      C ((n.choose k * (n + k).choose k : ℕ) : ℚ) * X ^ k).comp
      ((1 / 2 : ℚ) • (X - 1 : Polynomial ℚ))).eval₂ (QuadNeg7.toQuad ℚ) (-tAlphaK7) =
      ∑ k ∈ Finset.range (n + 1),
        ((n.choose k * (n + k).choose k : ℕ) : K7) * ((-tAlphaK7 - 1) / 2) ^ k := by
    rw [Polynomial.sum_comp, Polynomial.eval₂_finsetSum]
    refine Finset.sum_congr rfl ?_
    intro k _
    simp only [mul_comp, C_comp, pow_comp, X_comp, eval₂_mul, eval₂_C, eval₂_pow]
    simp only [map_natCast]
    congr 2
    rw [← C_mul', eval₂_mul, eval₂_C, eval₂_sub, eval₂_X, eval₂_one]
    have hhalf : QuadNeg7.toQuad ℚ (1 / 2 : ℚ) = (2 : K7)⁻¹ := by
      apply mul_left_cancel₀ two_ne_zero_K7
      rw [mul_inv_cancel₀ two_ne_zero_K7]
      ext <;> simp [QuadNeg7.toQuad]
    rw [hhalf, div_eq_inv_mul]
  rw [hcomp]
  apply isHalfO7_sum
  intro k _
  apply isHalfO7_mul (isHalfO7_natCast _)
  apply isHalfO7_pow
  have hval : (-tAlphaK7 - 1) / 2 = O7.toK7 ⟨-14, -3⟩ / (2 : K7) ^ 4 := by
    rw [div_eq_div_iff two_ne_zero_K7 (pow_ne_zero 4 two_ne_zero_K7)]
    ext <;> simp [O7.toK7, tAlphaK7] <;> norm_num
  exact ⟨4, ⟨-14, -3⟩, hval⟩

lemma isHalfO7_to_isPInt (p : ℕ) [Fact p.Prime] (hp2 : p ≠ 2)
    (r2 : ZMod (p ^ 2)) (hr2 : r2 ^ 2 = -7) (x y : ℤ) (hxy : x ^ 2 + 7 * y ^ 2 = (p : ℤ))
    (hwbar_mod : ZMod.castHom (dvd_pow_self p (show 2 ≠ 0 by decide)) (ZMod p)
      (evalO7 p hp2 r2 hr2 (wbar x y)) = 0)
    {z : K7} (hz : isHalfO7 z) : isPInt x y z := by
  rcases hz with ⟨k, a, rfl⟩
  rw [div_eq_mul_inv, ← inv_pow]
  exact isPInt_mul p hp2 r2 hr2 x y hxy hwbar_mod
    (isPInt_of_O7 x y p hxy a)
    (isPInt_pow p hp2 r2 hr2 x y hxy hwbar_mod (isPInt_inv_two p hp2 x y hxy) k)

/-- Formal power series with all coefficients in $\mathcal{O}_7[1/2]$. -/
def isHalfO7PS (f : PowerSeries K7) : Prop :=
  ∀ n : ℕ, isHalfO7 (PowerSeries.coeff n f)

lemma isHalfO7PS_zero : isHalfO7PS 0 := fun n => by simp [isHalfO7_zero]
lemma isHalfO7PS_one : isHalfO7PS 1 := fun n => by
  rw [PowerSeries.coeff_one]; split_ifs <;> [exact isHalfO7_one; exact isHalfO7_zero]
lemma isHalfO7PS_C {c : K7} (hc : isHalfO7 c) : isHalfO7PS (PowerSeries.C c) := fun n => by
  rw [PowerSeries.coeff_C]; split_ifs <;> [exact hc; exact isHalfO7_zero]
lemma isHalfO7PS_X : isHalfO7PS PowerSeries.X := fun n => by
  rw [PowerSeries.coeff_X]; split_ifs <;> [exact isHalfO7_one; exact isHalfO7_zero]
lemma isHalfO7PS_neg {f : PowerSeries K7} (hf : isHalfO7PS f) : isHalfO7PS (-f) := fun n => by
  rw [map_neg]; exact isHalfO7_neg (hf n)
lemma isHalfO7PS_add {f g : PowerSeries K7} (hf : isHalfO7PS f) (hg : isHalfO7PS g) :
    isHalfO7PS (f + g) := fun n => by
  rw [map_add]; exact isHalfO7_add (hf n) (hg n)
lemma isHalfO7PS_sub {f g : PowerSeries K7} (hf : isHalfO7PS f) (hg : isHalfO7PS g) :
    isHalfO7PS (f - g) := fun n => by
  rw [map_sub]; exact isHalfO7_sub (hf n) (hg n)
lemma isHalfO7PS_mul {f g : PowerSeries K7} (hf : isHalfO7PS f) (hg : isHalfO7PS g) :
    isHalfO7PS (f * g) := fun n => by
  rw [PowerSeries.coeff_mul]
  exact isHalfO7_sum _ _ (fun ab _ => isHalfO7_mul (hf ab.1) (hg ab.2))
lemma isHalfO7PS_pow {f : PowerSeries K7} (hf : isHalfO7PS f) (k : ℕ) :
    isHalfO7PS (f ^ k) := by
  induction k with
  | zero => simpa using isHalfO7PS_one
  | succ k ih => rw [pow_succ]; exact isHalfO7PS_mul ih hf

lemma isHalfO7PS_psInvOfOne {D : PowerSeries K7} (hD0 : PowerSeries.constantCoeff D = 1)
    (hD : isHalfO7PS D) : isHalfO7PS (psInvOfOne D hD0) := by
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    cases n with
    | zero =>
      rw [PowerSeries.coeff_zero_eq_constantCoeff, constantCoeff_psInvOfOne]
      exact isHalfO7_one
    | succ m =>
      have hmul := congrArg (PowerSeries.coeff (m + 1)) (mul_psInvOfOne D hD0)
      rw [PowerSeries.coeff_mul, PowerSeries.coeff_one, if_neg (Nat.succ_ne_zero m),
        Finset.Nat.sum_antidiagonal_eq_sum_range_succ
          (fun a b => PowerSeries.coeff a D * PowerSeries.coeff b (psInvOfOne D hD0)),
        Finset.sum_range_succ'] at hmul
      simp only [Nat.sub_zero, PowerSeries.coeff_zero_eq_constantCoeff, hD0, one_mul] at hmul
      have heq : PowerSeries.coeff (m + 1) (psInvOfOne D hD0) =
          - ∑ k ∈ Finset.range (m + 1),
              PowerSeries.coeff (k + 1) D * PowerSeries.coeff (m + 1 - (k + 1)) (psInvOfOne D hD0) :=
        eq_neg_of_add_eq_zero_right hmul
      rw [heq]
      apply isHalfO7_neg
      apply isHalfO7_sum
      intro k hk
      have hkm : k < m + 1 := Finset.mem_range.mp hk
      exact isHalfO7_mul (hD (k + 1)) (ih (m + 1 - (k + 1)) (by omega))

lemma isHalfO7PS_LuDeriv : isHalfO7PS LuDeriv := fun n => by
  simp only [LuDeriv, PowerSeries.coeff_mk]
  split_ifs
  · exact isHalfO7_Acoeff (n / 2)
  · exact isHalfO7_zero

lemma isHalfO7PS_yPS : isHalfO7PS yPS := by
  unfold yPS
  exact isHalfO7PS_mul
    (isHalfO7PS_mul (isHalfO7PS_sub isHalfO7PS_one (isHalfO7PS_pow isHalfO7PS_X 2))
      (isHalfO7PS_sub isHalfO7PS_one (isHalfO7PS_mul (isHalfO7PS_C isHalfO7_uK7)
        (isHalfO7PS_pow isHalfO7PS_X 2))))
    isHalfO7PS_LuDeriv

lemma isHalfO7PS_phiPS : isHalfO7PS phiPS := by
  unfold phiPS
  exact isHalfO7PS_mul
    (isHalfO7PS_mul (isHalfO7PS_C (isHalfO7_neg isHalfO7_piK7)) isHalfO7PS_X)
    (isHalfO7PS_psInvOfOne _
      (isHalfO7PS_add isHalfO7PS_one
        (isHalfO7PS_mul (isHalfO7PS_C isHalfO7_suK7) (isHalfO7PS_pow isHalfO7PS_X 2))))

lemma isHalfO7PS_yPhiPS : isHalfO7PS yPhiPS := by
  unfold yPhiPS
  exact isHalfO7PS_mul
    (isHalfO7PS_mul
      (isHalfO7PS_sub isHalfO7PS_one
        (isHalfO7PS_mul (isHalfO7PS_C isHalfO7_suK7) (isHalfO7PS_pow isHalfO7PS_X 2)))
      (isHalfO7PS_pow
        (isHalfO7PS_psInvOfOne _
          (isHalfO7PS_add isHalfO7PS_one
            (isHalfO7PS_mul (isHalfO7PS_C isHalfO7_suK7) (isHalfO7PS_pow isHalfO7PS_X 2)))) 2))
    isHalfO7PS_yPS

/-! #### Odd and even formal power series -/

def isOddPS (f : PowerSeries K7) : Prop :=
  ∀ n : ℕ, n % 2 = 0 → PowerSeries.coeff n f = 0

def isEvenPS (f : PowerSeries K7) : Prop :=
  ∀ n : ℕ, n % 2 = 1 → PowerSeries.coeff n f = 0

lemma isOddPS_zero : isOddPS 0 := fun _ _ => by simp
lemma isOddPS_X : isOddPS PowerSeries.X := fun n hn => by
  rw [PowerSeries.coeff_X]; split_ifs with h <;> [omega; rfl]
lemma isEvenPS_one : isEvenPS 1 := fun n hn => by
  rw [PowerSeries.coeff_one]; split_ifs with h <;> [omega; rfl]
lemma isEvenPS_C (c : K7) : isEvenPS (PowerSeries.C c) := fun n hn => by
  rw [PowerSeries.coeff_C]; split_ifs with h <;> [omega; rfl]
lemma isOddPS_neg {f : PowerSeries K7} (hf : isOddPS f) : isOddPS (-f) := fun n hn => by
  rw [map_neg, hf n hn, neg_zero]
lemma isEvenPS_neg {f : PowerSeries K7} (hf : isEvenPS f) : isEvenPS (-f) := fun n hn => by
  rw [map_neg, hf n hn, neg_zero]
lemma isOddPS_add {f g : PowerSeries K7} (hf : isOddPS f) (hg : isOddPS g) :
    isOddPS (f + g) := fun n hn => by
  rw [map_add, hf n hn, hg n hn, add_zero]
lemma isEvenPS_add {f g : PowerSeries K7} (hf : isEvenPS f) (hg : isEvenPS g) :
    isEvenPS (f + g) := fun n hn => by
  rw [map_add, hf n hn, hg n hn, add_zero]
lemma isEvenPS_sub {f g : PowerSeries K7} (hf : isEvenPS f) (hg : isEvenPS g) :
    isEvenPS (f - g) := fun n hn => by
  rw [map_sub, hf n hn, hg n hn, sub_zero]

lemma isOddPS_mul_even {f g : PowerSeries K7} (hf : isOddPS f) (hg : isEvenPS g) :
    isOddPS (f * g) := fun n hn => by
  rw [PowerSeries.coeff_mul]
  apply Finset.sum_eq_zero
  intro ab hab
  have hsum := Finset.mem_antidiagonal.mp hab
  by_cases ha : ab.1 % 2 = 0
  · rw [hf ab.1 ha, zero_mul]
  · rw [hg ab.2 (by omega), mul_zero]

lemma isEvenPS_mul_odd {f g : PowerSeries K7} (hf : isEvenPS f) (hg : isOddPS g) :
    isOddPS (f * g) := by
  rw [mul_comm]; exact isOddPS_mul_even hg hf

lemma isOddPS_mul_odd {f g : PowerSeries K7} (hf : isOddPS f) (hg : isOddPS g) :
    isEvenPS (f * g) := fun n hn => by
  rw [PowerSeries.coeff_mul]
  apply Finset.sum_eq_zero
  intro ab hab
  have hsum := Finset.mem_antidiagonal.mp hab
  by_cases ha : ab.1 % 2 = 0
  · rw [hf ab.1 ha, zero_mul]
  · rw [hg ab.2 (by omega), mul_zero]

lemma isEvenPS_mul_even {f g : PowerSeries K7} (hf : isEvenPS f) (hg : isEvenPS g) :
    isEvenPS (f * g) := fun n hn => by
  rw [PowerSeries.coeff_mul]
  apply Finset.sum_eq_zero
  intro ab hab
  have hsum := Finset.mem_antidiagonal.mp hab
  by_cases ha : ab.1 % 2 = 1
  · rw [hf ab.1 ha, zero_mul]
  · rw [hg ab.2 (by omega), mul_zero]

lemma isEvenPS_sq_of_odd {f : PowerSeries K7} (hf : isOddPS f) : isEvenPS (f ^ 2) := by
  rw [sq]; exact isOddPS_mul_odd hf hf

lemma isEvenPS_sq_of_even {f : PowerSeries K7} (hf : isEvenPS f) : isEvenPS (f ^ 2) := by
  rw [sq]; exact isEvenPS_mul_even hf hf

lemma isEvenPS_psInvOfOne {D : PowerSeries K7} (hD0 : PowerSeries.constantCoeff D = 1)
    (hD : isEvenPS D) : isEvenPS (psInvOfOne D hD0) := by
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    intro hn
    cases n with
    | zero => omega
    | succ m =>
      have hmul := congrArg (PowerSeries.coeff (m + 1)) (mul_psInvOfOne D hD0)
      rw [PowerSeries.coeff_mul, PowerSeries.coeff_one, if_neg (Nat.succ_ne_zero m),
        Finset.Nat.sum_antidiagonal_eq_sum_range_succ
          (fun a b => PowerSeries.coeff a D * PowerSeries.coeff b (psInvOfOne D hD0)),
        Finset.sum_range_succ'] at hmul
      simp only [Nat.sub_zero, PowerSeries.coeff_zero_eq_constantCoeff, hD0, one_mul] at hmul
      have hzero : ∑ k ∈ Finset.range (m + 1),
          PowerSeries.coeff (k + 1) D * PowerSeries.coeff (m + 1 - (k + 1)) (psInvOfOne D hD0) = 0 := by
        apply Finset.sum_eq_zero
        intro k hk
        have hkm : k < m + 1 := Finset.mem_range.mp hk
        by_cases hk1 : (k + 1) % 2 = 1
        · rw [hD (k + 1) hk1, zero_mul]
        · rw [ih (m + 1 - (k + 1)) (by omega) (by omega), mul_zero]
      rw [hzero, zero_add] at hmul
      exact hmul

lemma isEvenPS_LuDeriv : isEvenPS LuDeriv := fun n hn => by
  simp only [LuDeriv, PowerSeries.coeff_mk]
  rw [if_neg (by omega)]

lemma isEvenPS_yPS : isEvenPS yPS := by
  unfold yPS
  exact isEvenPS_mul_even
    (isEvenPS_mul_even (isEvenPS_sub isEvenPS_one (isEvenPS_sq_of_odd isOddPS_X))
      (isEvenPS_sub isEvenPS_one (isEvenPS_mul_even (isEvenPS_C uK7)
        (isEvenPS_sq_of_odd isOddPS_X))))
    isEvenPS_LuDeriv

lemma isOddPS_phiPS : isOddPS phiPS := by
  unfold phiPS
  exact isOddPS_mul_even
    (isEvenPS_mul_odd (isEvenPS_C (-piK7)) isOddPS_X)
    (isEvenPS_psInvOfOne _
      (isEvenPS_add isEvenPS_one
        (isEvenPS_mul_even (isEvenPS_C suK7) (isEvenPS_sq_of_odd isOddPS_X))))

lemma isEvenPS_yPhiPS : isEvenPS yPhiPS := by
  unfold yPhiPS
  exact isEvenPS_mul_even
    (isEvenPS_mul_even
      (isEvenPS_sub isEvenPS_one
        (isEvenPS_mul_even (isEvenPS_C suK7) (isEvenPS_sq_of_odd isOddPS_X)))
      (isEvenPS_sq_of_even
        (isEvenPS_psInvOfOne _
          (isEvenPS_add isEvenPS_one
            (isEvenPS_mul_even (isEvenPS_C suK7) (isEvenPS_sq_of_odd isOddPS_X))))))
    isEvenPS_yPS

lemma subst_neg_Lu {X : PowerSeries K7} (hX0 : PowerSeries.constantCoeff X = 0) :
    PowerSeries.subst (-X) Lu = -PowerSeries.subst X Lu := by
  have hnegX0 : PowerSeries.constantCoeff (-X) = 0 := by
    rw [map_neg]; exact neg_eq_zero.mpr hX0
  have hsub1 : PowerSeries.HasSubst (-X) :=
    PowerSeries.HasSubst.of_constantCoeff_zero hnegX0
  have hsub2 : PowerSeries.HasSubst X := PowerSeries.HasSubst.of_constantCoeff_zero hX0
  apply PowerSeries.ext
  intro m
  rw [map_neg, PowerSeries.coeff_subst' hsub1, PowerSeries.coeff_subst' hsub2, ← finsum_neg_distrib]
  refine finsum_congr fun d => ?_
  by_cases hd : d % 2 = 1
  · have hpow : (-X) ^ d = -(X ^ d) := by
      rw [neg_pow, Odd.neg_one_pow (Nat.odd_iff.mpr hd), neg_one_mul]
    rw [hpow, map_neg, smul_neg]
  · have hLu0 : PowerSeries.coeff d Lu = 0 := by
      simp only [Lu, PowerSeries.coeff_mk, if_neg hd]
    rw [hLu0, zero_smul, zero_smul, neg_zero]

/-! #### Bridging `RatFunc K7` and `PowerSeries K7` via `MatchesPS` -/

/-- A rational function $r \in K_7(X)$ matches a formal power series $f \in K_7[[X]]$
at $0$ if $r = N / D$ with $D(0) \neq 0$ and $D \cdot f = N$ in $K_7[[X]]$. -/
def MatchesPS (r : RatFunc K7) (f : PowerSeries K7) : Prop :=
  ∃ (N D : Polynomial K7), D.eval 0 ≠ 0 ∧
    r = algebraMap (Polynomial K7) (RatFunc K7) N / algebraMap (Polynomial K7) (RatFunc K7) D ∧
    (D : PowerSeries K7) * f = (N : PowerSeries K7)

private lemma poly_alg_ne_zero_of_eval_zero {D : Polynomial K7} (hD : D.eval 0 ≠ 0) :
    algebraMap (Polynomial K7) (RatFunc K7) D ≠ 0 := by
  intro h0
  have hD0 : D = 0 := RatFunc.algebraMap_injective K7 (h0.trans (map_zero _).symm)
  rw [hD0, Polynomial.eval_zero] at hD
  exact hD rfl

private lemma poly_ps_unit_of_eval_zero {D : Polynomial K7} (hD : D.eval 0 ≠ 0) :
    IsUnit (D : PowerSeries K7) := by
  rw [PowerSeries.isUnit_iff_constantCoeff]
  have hcc : PowerSeries.constantCoeff (D : PowerSeries K7) = D.eval 0 := by
    rw [← PowerSeries.coeff_zero_eq_constantCoeff, Polynomial.coeff_coe, Polynomial.coeff_zero_eq_eval_zero]
  rw [hcc]
  exact isUnit_iff_ne_zero.mpr hD

lemma MatchesPS_poly (P : Polynomial K7) :
    MatchesPS (algebraMap (Polynomial K7) (RatFunc K7) P) (P : PowerSeries K7) :=
  ⟨P, 1, by simp, by simp, by simp⟩

lemma MatchesPS_zero : MatchesPS 0 0 := by
  simpa using MatchesPS_poly 0

lemma MatchesPS_one : MatchesPS 1 1 := by
  simpa using MatchesPS_poly 1

lemma MatchesPS_C (c : K7) :
    MatchesPS (algebraMap (Polynomial K7) (RatFunc K7) (C c)) (PowerSeries.C c) := by
  simpa [Polynomial.coe_C] using MatchesPS_poly (C c)

lemma MatchesPS_X :
    MatchesPS (algebraMap (Polynomial K7) (RatFunc K7) X) PowerSeries.X := by
  simpa [Polynomial.coe_X] using MatchesPS_poly X

lemma MatchesPS_neg {r : RatFunc K7} {f : PowerSeries K7} (h : MatchesPS r f) :
    MatchesPS (-r) (-f) := by
  rcases h with ⟨N, D, hD0, hr, hps⟩
  refine ⟨-N, D, hD0, ?_, ?_⟩
  · rw [hr, map_neg, ← neg_div]
  · rw [Polynomial.coe_neg, mul_neg, hps]

lemma MatchesPS_add {r1 r2 : RatFunc K7} {f1 f2 : PowerSeries K7}
    (h1 : MatchesPS r1 f1) (h2 : MatchesPS r2 f2) :
    MatchesPS (r1 + r2) (f1 + f2) := by
  rcases h1 with ⟨N1, D1, hD1, hr1, hps1⟩
  rcases h2 with ⟨N2, D2, hD2, hr2, hps2⟩
  have ha1 := poly_alg_ne_zero_of_eval_zero hD1
  have ha2 := poly_alg_ne_zero_of_eval_zero hD2
  refine ⟨N1 * D2 + N2 * D1, D1 * D2, by simp [hD1, hD2], ?_, ?_⟩
  · rw [hr1, hr2, map_add, map_mul, map_mul, map_mul]
    field_simp [ha1, ha2]
  · simp only [Polynomial.coe_add, Polynomial.coe_mul]
    calc (D1 : PowerSeries K7) * (D2 : PowerSeries K7) * (f1 + f2)
        = (D2 : PowerSeries K7) * ((D1 : PowerSeries K7) * f1) +
            (D1 : PowerSeries K7) * ((D2 : PowerSeries K7) * f2) := by ring
      _ = (D2 : PowerSeries K7) * (N1 : PowerSeries K7) +
            (D1 : PowerSeries K7) * (N2 : PowerSeries K7) := by rw [hps1, hps2]
      _ = (N1 : PowerSeries K7) * (D2 : PowerSeries K7) +
            (N2 : PowerSeries K7) * (D1 : PowerSeries K7) := by ring

lemma MatchesPS_sub {r1 r2 : RatFunc K7} {f1 f2 : PowerSeries K7}
    (h1 : MatchesPS r1 f1) (h2 : MatchesPS r2 f2) :
    MatchesPS (r1 - r2) (f1 - f2) := by
  rw [sub_eq_add_neg, sub_eq_add_neg]
  exact MatchesPS_add h1 (MatchesPS_neg h2)

lemma MatchesPS_mul {r1 r2 : RatFunc K7} {f1 f2 : PowerSeries K7}
    (h1 : MatchesPS r1 f1) (h2 : MatchesPS r2 f2) :
    MatchesPS (r1 * r2) (f1 * f2) := by
  rcases h1 with ⟨N1, D1, hD1, hr1, hps1⟩
  rcases h2 with ⟨N2, D2, hD2, hr2, hps2⟩
  refine ⟨N1 * N2, D1 * D2, by simp [hD1, hD2], ?_, ?_⟩
  · rw [hr1, hr2, map_mul, map_mul]; ring
  · simp only [Polynomial.coe_mul]
    calc (D1 : PowerSeries K7) * (D2 : PowerSeries K7) * (f1 * f2)
        = ((D1 : PowerSeries K7) * f1) * ((D2 : PowerSeries K7) * f2) := by ring
      _ = (N1 : PowerSeries K7) * (N2 : PowerSeries K7) := by rw [hps1, hps2]

lemma MatchesPS_pow {r : RatFunc K7} {f : PowerSeries K7} (h : MatchesPS r f) (n : ℕ) :
    MatchesPS (r ^ n) (f ^ n) := by
  induction n with
  | zero => simpa using MatchesPS_one
  | succ n ih => rw [pow_succ, pow_succ]; exact MatchesPS_mul ih h

lemma MatchesPS_inv {r : RatFunc K7} {f fi : PowerSeries K7}
    (h : MatchesPS r f) (hfi : f * fi = 1) : MatchesPS r⁻¹ fi := by
  rcases h with ⟨N, D, hD0, hr, hps⟩
  have hN0 : N.eval 0 ≠ 0 := by
    have hcc := congrArg PowerSeries.constantCoeff hps
    have hccD : PowerSeries.constantCoeff (D : PowerSeries K7) = D.eval 0 := by
      rw [← PowerSeries.coeff_zero_eq_constantCoeff, Polynomial.coeff_coe, Polynomial.coeff_zero_eq_eval_zero]
    have hccN : PowerSeries.constantCoeff (N : PowerSeries K7) = N.eval 0 := by
      rw [← PowerSeries.coeff_zero_eq_constantCoeff, Polynomial.coeff_coe, Polynomial.coeff_zero_eq_eval_zero]
    have hf0 : PowerSeries.constantCoeff f ≠ 0 := by
      intro h0
      have h1 := congrArg PowerSeries.constantCoeff hfi
      rw [map_mul, h0, zero_mul, map_one] at h1
      exact zero_ne_one h1
    rw [map_mul, hccD, hccN] at hcc
    rw [← hcc]
    exact mul_ne_zero hD0 hf0
  refine ⟨D, N, hN0, by rw [hr, inv_div], ?_⟩
  calc (N : PowerSeries K7) * fi = ((D : PowerSeries K7) * f) * fi := by rw [hps]
    _ = (D : PowerSeries K7) * (f * fi) := by ring
    _ = (D : PowerSeries K7) := by rw [hfi, mul_one]

lemma MatchesPS_unique_rat {r1 r2 : RatFunc K7} {f : PowerSeries K7}
    (h1 : MatchesPS r1 f) (h2 : MatchesPS r2 f) : r1 = r2 := by
  rcases h1 with ⟨N1, D1, hD1, hr1, hps1⟩
  rcases h2 with ⟨N2, D2, hD2, hr2, hps2⟩
  have hpoly_ps : ((N1 * D2 : Polynomial K7) : PowerSeries K7) =
      ((N2 * D1 : Polynomial K7) : PowerSeries K7) := by
    simp only [Polynomial.coe_mul]
    calc (N1 : PowerSeries K7) * (D2 : PowerSeries K7)
        = ((D1 : PowerSeries K7) * f) * (D2 : PowerSeries K7) := by rw [hps1]
      _ = ((D2 : PowerSeries K7) * f) * (D1 : PowerSeries K7) := by ring
      _ = (N2 : PowerSeries K7) * (D1 : PowerSeries K7) := by rw [hps2]
  have hpoly : N1 * D2 = N2 * D1 := Polynomial.coe_injective K7 hpoly_ps
  have ha1 := poly_alg_ne_zero_of_eval_zero hD1
  have ha2 := poly_alg_ne_zero_of_eval_zero hD2
  rw [hr1, hr2, div_eq_div_iff ha1 ha2]
  simpa only [map_mul] using congrArg (algebraMap (Polynomial K7) (RatFunc K7)) hpoly

lemma MatchesPS_unique_ps {r : RatFunc K7} {f1 f2 : PowerSeries K7}
    (h1 : MatchesPS r f1) (h2 : MatchesPS r f2) : f1 = f2 := by
  rcases h1 with ⟨N1, D1, hD1, hr1, hps1⟩
  rcases h2 with ⟨N2, D2, hD2, hr2, hps2⟩
  have ha1 := poly_alg_ne_zero_of_eval_zero hD1
  have ha2 := poly_alg_ne_zero_of_eval_zero hD2
  have hpoly : N1 * D2 = N2 * D1 := by
    apply RatFunc.algebraMap_injective K7
    simp only [map_mul]
    rw [hr1] at hr2
    exact (div_eq_div_iff ha1 ha2).mp hr2
  have hprod : ((D1 * D2 : Polynomial K7) : PowerSeries K7) * (f1 - f2) = 0 := by
    simp only [Polynomial.coe_mul]
    calc (D1 : PowerSeries K7) * (D2 : PowerSeries K7) * (f1 - f2)
        = ((D1 : PowerSeries K7) * f1) * (D2 : PowerSeries K7) -
            ((D2 : PowerSeries K7) * f2) * (D1 : PowerSeries K7) := by ring
      _ = (N1 : PowerSeries K7) * (D2 : PowerSeries K7) -
            (N2 : PowerSeries K7) * (D1 : PowerSeries K7) := by rw [hps1, hps2]
      _ = ((N1 * D2 : Polynomial K7) : PowerSeries K7) -
            ((N2 * D1 : Polynomial K7) : PowerSeries K7) := by simp [Polynomial.coe_mul]
      _ = 0 := by rw [hpoly, sub_self]
  have hu : IsUnit ((D1 * D2 : Polynomial K7) : PowerSeries K7) :=
    poly_ps_unit_of_eval_zero (by simp [hD1, hD2])
  obtain ⟨u, hu_eq⟩ := hu
  have hsub : f1 - f2 = 0 := by
    calc f1 - f2 = (u⁻¹ : (PowerSeries K7)ˣ) * ((u : PowerSeries K7) * (f1 - f2)) := by
          rw [← mul_assoc]; simp
      _ = (u⁻¹ : (PowerSeries K7)ˣ) * 0 := by rw [hu_eq, hprod]
      _ = 0 := mul_zero _
  exact sub_eq_zero.mp hsub

lemma MatchesPS_num_denom {r : RatFunc K7} {f : PowerSeries K7} (h : MatchesPS r f) :
    r.denom.eval 0 ≠ 0 ∧ (r.denom : PowerSeries K7) * f = (r.num : PowerSeries K7) := by
  rcases h with ⟨N, D, hD0, hr, hps⟩
  have haD := poly_alg_ne_zero_of_eval_zero hD0
  have haDen : algebraMap (Polynomial K7) (RatFunc K7) r.denom ≠ 0 := by
    intro h0; exact r.denom_ne_zero (RatFunc.algebraMap_injective K7 (h0.trans (map_zero _).symm))
  have hcross : r.num * D = N * r.denom := by
    apply RatFunc.algebraMap_injective K7
    simp only [map_mul]
    have hnd : r = algebraMap (Polynomial K7) (RatFunc K7) r.num /
        algebraMap (Polynomial K7) (RatFunc K7) r.denom := (RatFunc.num_div_denom r).symm
    rw [hnd] at hr
    exact (div_eq_div_iff haDen haD).mp hr
  have hden0 : r.denom.eval 0 ≠ 0 := by
    intro h0
    have hX_dvd_den : (X : Polynomial K7) ∣ r.denom := by
      simpa using Polynomial.dvd_iff_isRoot.mpr h0
    have hX_irr : Irreducible (X : Polynomial K7) := Polynomial.irreducible_X
    have hX_prime : Prime (X : Polynomial K7) :=
      UniqueFactorizationMonoid.irreducible_iff_prime.mp hX_irr
    have hX_dvd_prod : (X : Polynomial K7) ∣ r.num * D := by
      rw [hcross]; exact dvd_mul_of_dvd_right hX_dvd_den N
    rcases hX_prime.dvd_or_dvd hX_dvd_prod with hXn | hXD
    · exact hX_irr.not_isUnit (r.isCoprime_num_denom.isUnit_of_dvd' hXn hX_dvd_den)
    · exact hD0 (Polynomial.dvd_iff_isRoot.mp (by simpa using hXD))
  refine ⟨hden0, ?_⟩
  have hmul : (D : PowerSeries K7) * ((r.denom : PowerSeries K7) * f - (r.num : PowerSeries K7)) = 0 := by
    calc (D : PowerSeries K7) * ((r.denom : PowerSeries K7) * f - (r.num : PowerSeries K7))
        = (r.denom : PowerSeries K7) * ((D : PowerSeries K7) * f) -
            ((r.num * D : Polynomial K7) : PowerSeries K7) := by simp [Polynomial.coe_mul]; ring
      _ = (r.denom : PowerSeries K7) * (N : PowerSeries K7) -
            ((N * r.denom : Polynomial K7) : PowerSeries K7) := by rw [hps, hcross]
      _ = 0 := by simp [Polynomial.coe_mul]; ring
  obtain ⟨u, hu⟩ := poly_ps_unit_of_eval_zero hD0
  have hsub : (r.denom : PowerSeries K7) * f - (r.num : PowerSeries K7) = 0 := by
    calc (r.denom : PowerSeries K7) * f - (r.num : PowerSeries K7)
        = (u⁻¹ : (PowerSeries K7)ˣ) *
            ((u : PowerSeries K7) * ((r.denom : PowerSeries K7) * f - (r.num : PowerSeries K7))) := by
          rw [← mul_assoc]; simp
      _ = (u⁻¹ : (PowerSeries K7)ˣ) * 0 := by rw [hu, hmul]
      _ = 0 := mul_zero _
  exact sub_eq_zero.mp hsub

/-! #### The quadratic function field `QuadF = K7(X)[y] / (y^2 - F)` -/

noncomputable def F_poly : Polynomial K7 :=
  (1 - X ^ 2) * (1 - C uK7 * X ^ 2)

noncomputable def F_rat : RatFunc K7 :=
  algebraMap (Polynomial K7) (RatFunc K7) F_poly

lemma MatchesPS_F_rat : MatchesPS F_rat (yPS ^ 2) := by
  have h : (F_poly : PowerSeries K7) = yPS ^ 2 := by
    rw [yPS_sq, F_poly]
    simp [Polynomial.coe_mul, Polynomial.coe_sub, Polynomial.coe_pow, Polynomial.coe_C,
      Polynomial.coe_X]
  rw [← h]
  exact MatchesPS_poly F_poly

lemma F_rat_not_square (c : RatFunc K7) : c ^ 2 ≠ F_rat := by
  intro hsq
  set N := c.num
  set D := c.denom
  have hD : D ≠ 0 := c.denom_ne_zero
  have hcop : IsCoprime N D := c.isCoprime_num_denom
  have haD : algebraMap (Polynomial K7) (RatFunc K7) D ≠ 0 := by
    intro h0; exact hD (RatFunc.algebraMap_injective K7 (h0.trans (map_zero _).symm))
  have hpoly : N ^ 2 = F_poly * D ^ 2 := by
    apply RatFunc.algebraMap_injective K7
    simp only [map_mul, map_pow]
    have hc : c = algebraMap (Polynomial K7) (RatFunc K7) N /
        algebraMap (Polynomial K7) (RatFunc K7) D := (RatFunc.num_div_denom c).symm
    rw [hc, div_pow] at hsq
    have h1 := (div_eq_iff (pow_ne_zero 2 haD)).mp hsq
    simpa [F_rat] using h1
  set q : Polynomial K7 := X - 1
  have hq_irr : Irreducible q := Polynomial.irreducible_X_sub_C 1
  have hq_prime : Prime q := UniqueFactorizationMonoid.irreducible_iff_prime.mp hq_irr
  have hF_fac : F_poly = q * (-(X + 1) * (1 - C uK7 * X ^ 2)) := by
    simp only [F_poly, q]; ring
  have hq_dvd_N2 : q ∣ N ^ 2 := by
    rw [hpoly, hF_fac, mul_assoc]; exact dvd_mul_right q _
  have hq_dvd_N : q ∣ N := hq_prime.dvd_of_dvd_pow hq_dvd_N2
  obtain ⟨N1, hN1⟩ := hq_dvd_N
  have hq_ne : q ≠ 0 := hq_irr.ne_zero
  have hq_dvd_rem : q ∣ (-(X + 1) * (1 - C uK7 * X ^ 2)) * D ^ 2 := by
    refine ⟨N1 ^ 2, ?_⟩
    apply mul_left_cancel₀ hq_ne
    calc q * ((-(X + 1) * (1 - C uK7 * X ^ 2)) * D ^ 2)
        = (q * (-(X + 1) * (1 - C uK7 * X ^ 2))) * D ^ 2 := by ring
      _ = F_poly * D ^ 2 := by rw [← hF_fac]
      _ = N ^ 2 := hpoly.symm
      _ = (q * N1) ^ 2 := by rw [hN1]
      _ = q * (q * N1 ^ 2) := by ring
  rcases hq_prime.dvd_or_dvd hq_dvd_rem with hqR | hqD2
  · have hroot : (-(X + 1) * (1 - C uK7 * X ^ 2)).eval 1 = 0 := by
      have : (X - C (1 : K7)) ∣ (-(X + 1) * (1 - C uK7 * X ^ 2)) := by simpa [q] using hqR
      exact Polynomial.dvd_iff_isRoot.mp this
    simp only [eval_mul, eval_neg, eval_add, eval_X, eval_one, eval_sub, eval_C, eval_pow,
      one_pow, mul_one] at hroot
    have h2ne : -((1 : K7) + 1) ≠ 0 := by
      intro h0; have := congrArg QuadNeg7.re h0; simp at this
    have hu1 : 1 - uK7 = 0 := (mul_eq_zero.mp hroot).resolve_left h2ne
    exact uK7_ne_one (sub_eq_zero.mp hu1).symm
  · have hqD : q ∣ D := hq_prime.dvd_of_dvd_pow hqD2
    exact hq_irr.not_isUnit (hcop.isUnit_of_dvd' ⟨N1, hN1⟩ hqD)

/-- Elements $c_0 + c_1 y$ of the quadratic function field $K_7(X)[y]/(y^2 - F(X))$. -/
@[ext]
structure QuadF where
  c0 : RatFunc K7
  c1 : RatFunc K7

namespace QuadF

noncomputable instance : Zero QuadF := ⟨⟨0, 0⟩⟩
noncomputable instance : One QuadF := ⟨⟨1, 0⟩⟩
noncomputable instance : Add QuadF := ⟨fun a b => ⟨a.c0 + b.c0, a.c1 + b.c1⟩⟩
noncomputable instance : Neg QuadF := ⟨fun a => ⟨-a.c0, -a.c1⟩⟩
noncomputable instance : Sub QuadF := ⟨fun a b => ⟨a.c0 - b.c0, a.c1 - b.c1⟩⟩
noncomputable instance : Mul QuadF :=
  ⟨fun a b => ⟨a.c0 * b.c0 + F_rat * a.c1 * b.c1, a.c0 * b.c1 + a.c1 * b.c0⟩⟩
noncomputable instance : NatCast QuadF := ⟨fun n => ⟨n, 0⟩⟩
noncomputable instance : IntCast QuadF := ⟨fun z => ⟨z, 0⟩⟩

@[simp] lemma zero_c0 : (0 : QuadF).c0 = 0 := rfl
@[simp] lemma zero_c1 : (0 : QuadF).c1 = 0 := rfl
@[simp] lemma one_c0 : (1 : QuadF).c0 = 1 := rfl
@[simp] lemma one_c1 : (1 : QuadF).c1 = 0 := rfl
@[simp] lemma add_c0 (a b : QuadF) : (a + b).c0 = a.c0 + b.c0 := rfl
@[simp] lemma add_c1 (a b : QuadF) : (a + b).c1 = a.c1 + b.c1 := rfl
@[simp] lemma neg_c0 (a : QuadF) : (-a).c0 = -a.c0 := rfl
@[simp] lemma neg_c1 (a : QuadF) : (-a).c1 = -a.c1 := rfl
@[simp] lemma sub_c0 (a b : QuadF) : (a - b).c0 = a.c0 - b.c0 := rfl
@[simp] lemma sub_c1 (a b : QuadF) : (a - b).c1 = a.c1 - b.c1 := rfl
@[simp] lemma mul_c0 (a b : QuadF) : (a * b).c0 = a.c0 * b.c0 + F_rat * a.c1 * b.c1 := rfl
@[simp] lemma mul_c1 (a b : QuadF) : (a * b).c1 = a.c0 * b.c1 + a.c1 * b.c0 := rfl
@[simp] lemma natCast_c0 (n : ℕ) : (n : QuadF).c0 = n := rfl
@[simp] lemma natCast_c1 (n : ℕ) : (n : QuadF).c1 = 0 := rfl
@[simp] lemma intCast_c0 (z : ℤ) : (z : QuadF).c0 = z := rfl
@[simp] lemma intCast_c1 (z : ℤ) : (z : QuadF).c1 = 0 := rfl

noncomputable instance : CommRing QuadF where
  add_assoc a b c := by ext <;> simp [add_assoc]
  zero_add a := by ext <;> simp
  add_zero a := by ext <;> simp
  nsmul := nsmulRec
  add_comm a b := by ext <;> simp [add_comm]
  zsmul := zsmulRec
  neg_add_cancel a := by ext <;> simp
  sub_eq_add_neg a b := by ext <;> simp [sub_eq_add_neg]
  mul_assoc a b c := by ext <;> simp <;> ring
  one_mul a := by ext <;> simp
  mul_one a := by ext <;> simp
  left_distrib a b c := by ext <;> simp <;> ring
  right_distrib a b c := by ext <;> simp <;> ring
  zero_mul a := by ext <;> simp
  mul_zero a := by ext <;> simp
  mul_comm a b := by ext <;> simp <;> ring
  natCast_zero := by ext <;> simp
  natCast_succ n := by ext <;> simp
  intCast_ofNat n := by ext <;> simp
  intCast_negSucc n := by ext <;> simp [Int.negSucc_eq]

private lemma norm_ne_zero {a : QuadF} (ha : a ≠ 0) : a.c0 ^ 2 - F_rat * a.c1 ^ 2 ≠ 0 := by
  intro h0
  by_cases hc1 : a.c1 = 0
  · rw [hc1, zero_pow (show 2 ≠ 0 by decide), mul_zero, sub_zero] at h0
    have hc0 : a.c0 = 0 := sq_eq_zero_iff.mp h0
    exact ha (by ext <;> simp [hc0, hc1])
  · apply F_rat_not_square (a.c0 / a.c1)
    rw [div_pow, div_eq_iff (pow_ne_zero 2 hc1)]
    linear_combination h0

noncomputable instance : Inv QuadF :=
  ⟨fun a => ⟨a.c0 / (a.c0 ^ 2 - F_rat * a.c1 ^ 2), -a.c1 / (a.c0 ^ 2 - F_rat * a.c1 ^ 2)⟩⟩

noncomputable instance : Field QuadF where
  exists_pair_ne := ⟨0, 1, by intro h; have := congrArg QuadF.c0 h; simp at this⟩
  mul_inv_cancel a ha := by
    have hn : a.c0 ^ 2 - F_rat * a.c1 ^ 2 ≠ 0 := norm_ne_zero ha
    ext
    · change a.c0 * (a.c0 / (a.c0 ^ 2 - F_rat * a.c1 ^ 2)) +
        F_rat * a.c1 * (-a.c1 / (a.c0 ^ 2 - F_rat * a.c1 ^ 2)) = 1
      field_simp [hn]; ring
    · change a.c0 * (-a.c1 / (a.c0 ^ 2 - F_rat * a.c1 ^ 2)) +
        a.c1 * (a.c0 / (a.c0 ^ 2 - F_rat * a.c1 ^ 2)) = 0
      field_simp [hn]; ring
  inv_zero := by
    ext
    · change (0 : RatFunc K7) / ((0 : RatFunc K7) ^ 2 - F_rat * (0 : RatFunc K7) ^ 2) = 0; simp
    · change -(0 : RatFunc K7) / ((0 : RatFunc K7) ^ 2 - F_rat * (0 : RatFunc K7) ^ 2) = 0; simp
  nnqsmul := _
  nnqsmul_def := fun _ _ => rfl
  qsmul := _
  qsmul_def := fun _ _ => rfl

@[simp] lemma ofNat_c0 (n : ℕ) [n.AtLeastTwo] :
    (no_index (OfNat.ofNat n) : QuadF).c0 = OfNat.ofNat n := rfl
@[simp] lemma ofNat_c1 (n : ℕ) [n.AtLeastTwo] :
    (no_index (OfNat.ofNat n) : QuadF).c1 = 0 := rfl

noncomputable def ofRat : RatFunc K7 →+* QuadF where
  toFun r := ⟨r, 0⟩
  map_one' := rfl
  map_mul' a b := by ext <;> simp
  map_zero' := rfl
  map_add' a b := by ext <;> simp

@[simp] lemma ofRat_c0 (r : RatFunc K7) : (ofRat r).c0 = r := rfl
@[simp] lemma ofRat_c1 (r : RatFunc K7) : (ofRat r).c1 = 0 := rfl

noncomputable def y : QuadF := ⟨0, 1⟩

@[simp] lemma y_c0 : y.c0 = 0 := rfl
@[simp] lemma y_c1 : y.c1 = 1 := rfl
lemma y_sq : y ^ 2 = ofRat F_rat := by ext <;> simp [sq]

lemma inv_ofRat (r : RatFunc K7) : (ofRat r)⁻¹ = ofRat r⁻¹ := by
  by_cases hr : r = 0
  · subst hr; simp
  · apply mul_left_cancel₀ (show ofRat r ≠ 0 by intro h; exact hr (congrArg QuadF.c0 h))
    rw [mul_inv_cancel₀ (show ofRat r ≠ 0 by intro h; exact hr (congrArg QuadF.c0 h)),
      ← map_mul, mul_inv_cancel₀ hr, map_one]

end QuadF

/-- Matching between an element $q = c_0 + c_1 y \in \mathrm{QuadF}$ and a formal power series
$f \in K_7[[X]]$: $c_0 \leftrightarrow f_0$, $c_1 \leftrightarrow f_1$, and $f = f_0 + f_1 y(X)$. -/
def MatchesQuadF (q : QuadF) (f : PowerSeries K7) : Prop :=
  ∃ (f0 f1 : PowerSeries K7), MatchesPS q.c0 f0 ∧ MatchesPS q.c1 f1 ∧ f = f0 + f1 * yPS

lemma MatchesQuadF_ofRat {r : RatFunc K7} {f : PowerSeries K7} (h : MatchesPS r f) :
    MatchesQuadF (QuadF.ofRat r) f :=
  ⟨f, 0, h, MatchesPS_zero, by simp⟩

lemma MatchesQuadF_y : MatchesQuadF QuadF.y yPS :=
  ⟨0, 1, MatchesPS_zero, MatchesPS_one, by simp⟩

lemma MatchesQuadF_zero : MatchesQuadF 0 0 := MatchesQuadF_ofRat MatchesPS_zero
lemma MatchesQuadF_one : MatchesQuadF 1 1 := MatchesQuadF_ofRat MatchesPS_one

lemma MatchesQuadF_neg {q : QuadF} {f : PowerSeries K7} (h : MatchesQuadF q f) :
    MatchesQuadF (-q) (-f) := by
  rcases h with ⟨f0, f1, h0, h1, rfl⟩
  exact ⟨-f0, -f1, MatchesPS_neg h0, MatchesPS_neg h1, by ring⟩

lemma MatchesQuadF_add {q1 q2 : QuadF} {f1 f2 : PowerSeries K7}
    (h1 : MatchesQuadF q1 f1) (h2 : MatchesQuadF q2 f2) :
    MatchesQuadF (q1 + q2) (f1 + f2) := by
  rcases h1 with ⟨a0, a1, ha0, ha1, rfl⟩
  rcases h2 with ⟨b0, b1, hb0, hb1, rfl⟩
  exact ⟨a0 + b0, a1 + b1, MatchesPS_add ha0 hb0, MatchesPS_add ha1 hb1, by ring⟩

lemma MatchesQuadF_sub {q1 q2 : QuadF} {f1 f2 : PowerSeries K7}
    (h1 : MatchesQuadF q1 f1) (h2 : MatchesQuadF q2 f2) :
    MatchesQuadF (q1 - q2) (f1 - f2) := by
  rw [sub_eq_add_neg, sub_eq_add_neg]
  exact MatchesQuadF_add h1 (MatchesQuadF_neg h2)

lemma MatchesQuadF_mul {q1 q2 : QuadF} {f1 f2 : PowerSeries K7}
    (h1 : MatchesQuadF q1 f1) (h2 : MatchesQuadF q2 f2) :
    MatchesQuadF (q1 * q2) (f1 * f2) := by
  rcases h1 with ⟨a0, a1, ha0, ha1, rfl⟩
  rcases h2 with ⟨b0, b1, hb0, hb1, rfl⟩
  refine ⟨a0 * b0 + yPS ^ 2 * a1 * b1, a0 * b1 + a1 * b0, ?_, ?_, by ring⟩
  · exact MatchesPS_add (MatchesPS_mul ha0 hb0)
      (MatchesPS_mul (MatchesPS_mul MatchesPS_F_rat ha1) hb1)
  · exact MatchesPS_add (MatchesPS_mul ha0 hb1) (MatchesPS_mul ha1 hb0)

lemma MatchesQuadF_pow {q : QuadF} {f : PowerSeries K7} (h : MatchesQuadF q f) (n : ℕ) :
    MatchesQuadF (q ^ n) (f ^ n) := by
  induction n with
  | zero => simpa using MatchesQuadF_one
  | succ n ih => rw [pow_succ, pow_succ]; exact MatchesQuadF_mul ih h

lemma MatchesQuadF_pure {q : QuadF} {f : PowerSeries K7} (h : MatchesQuadF q f) (hc1 : q.c1 = 0) :
    MatchesPS q.c0 f := by
  rcases h with ⟨f0, f1, h0, h1, rfl⟩
  rw [hc1] at h1
  have hf1 : f1 = 0 := MatchesPS_unique_ps h1 MatchesPS_zero
  rw [hf1, zero_mul, add_zero]
  exact h0

lemma MatchesQuadF_div_pure {q1 q2 : QuadF} {f1 f2 f2i : PowerSeries K7}
    (h1 : MatchesQuadF q1 f1) (h2 : MatchesQuadF q2 f2) (hc1 : q2.c1 = 0) (hi : f2 * f2i = 1) :
    MatchesQuadF (q1 / q2) (f1 * f2i) := by
  have hq2 : q2 = QuadF.ofRat q2.c0 := by ext <;> simp [hc1]
  rw [div_eq_mul_inv, hq2, QuadF.inv_ofRat]
  exact MatchesQuadF_mul h1 (MatchesQuadF_ofRat (MatchesPS_inv (MatchesQuadF_pure h2 hc1) hi))

lemma MatchesQuadF_unique {q1 q2 : QuadF} {f : PowerSeries K7}
    (h1 : MatchesQuadF q1 f) (h2 : MatchesQuadF q2 f) : q1 = q2 := by
  have hdiff : MatchesQuadF (q1 - q2) 0 := by
    simpa [sub_self] using MatchesQuadF_sub h1 h2
  rcases hdiff with ⟨f0, f1, hf0, hf1, hsum⟩
  have hf0_eq : f0 = -(f1 * yPS) := by linear_combination -hsum
  have hsq_ps : f0 ^ 2 = f1 ^ 2 * yPS ^ 2 := by rw [hf0_eq]; ring
  have hm_lhs : MatchesPS ((q1 - q2).c0 ^ 2) (f0 ^ 2) := MatchesPS_pow hf0 2
  have hm_rhs : MatchesPS ((q1 - q2).c1 ^ 2 * F_rat) (f1 ^ 2 * yPS ^ 2) :=
    MatchesPS_mul (MatchesPS_pow hf1 2) MatchesPS_F_rat
  rw [← hsq_ps] at hm_rhs
  have hrat := MatchesPS_unique_rat hm_lhs hm_rhs
  have hc1_zero : (q1 - q2).c1 = 0 := by
    by_contra hne
    apply F_rat_not_square ((q1 - q2).c0 / (q1 - q2).c1)
    rw [div_pow, div_eq_iff (pow_ne_zero 2 hne), hrat, mul_comm]
  have hc0_zero : (q1 - q2).c0 = 0 := by
    rw [hc1_zero, zero_pow (show 2 ≠ 0 by decide), zero_mul] at hrat
    exact sq_eq_zero_iff.mp hrat
  have hq_zero : q1 - q2 = 0 := by ext <;> simp [hc0_zero, hc1_zero]
  exact sub_eq_zero.mp hq_zero

/-! ### Part C1: Group of rational + power-series points `pt (a b : ℤ)` on the Jacobi quartic -/

/-- A point on the Jacobi quartic carrying BOTH its formal power series `(X, Y)` and its exact
`QuadF` representation `(qX, qY)`, along with odd/even parity and $\mathcal{O}_7[1/2]$ integrality. -/
structure Pt where
  X : PowerSeries K7
  Y : PowerSeries K7
  hX0 : PowerSeries.constantCoeff X = 0
  hY0 : PowerSeries.constantCoeff Y = 1
  hcurve : Y ^ 2 = (1 - X ^ 2) * (1 - PowerSeries.C uK7 * X ^ 2)
  hX_odd : isOddPS X
  hY_even : isEvenPS Y
  hX_half : isHalfO7PS X
  hY_half : isHalfO7PS Y
  qX : QuadF
  qY : QuadF
  hX_match : MatchesQuadF qX X
  hY_match : MatchesQuadF qY Y
  par : Bool
  hpar : if par then (qX.c0 = 0 ∧ qY.c1 = 0) else (qX.c1 = 0 ∧ qY.c0 = 0)

noncomputable def uQuadF : QuadF :=
  QuadF.ofRat (algebraMap (Polynomial K7) (RatFunc K7) (C uK7))

lemma MatchesQuadF_uQuadF : MatchesQuadF uQuadF (PowerSeries.C uK7) :=
  MatchesQuadF_ofRat (MatchesPS_C uK7)

lemma Pt.qcurve (P : Pt) :
    P.qY ^ 2 = (1 - P.qX ^ 2) * (1 - uQuadF * P.qX ^ 2) := by
  apply MatchesQuadF_unique (MatchesQuadF_pow P.hY_match 2)
  rw [P.hcurve]
  exact MatchesQuadF_mul
    (MatchesQuadF_sub MatchesQuadF_one (MatchesQuadF_pow P.hX_match 2))
    (MatchesQuadF_sub MatchesQuadF_one
      (MatchesQuadF_mul MatchesQuadF_uQuadF (MatchesQuadF_pow P.hX_match 2)))

lemma Pt.qX_sq_c1 (P : Pt) : (P.qX ^ 2).c1 = 0 := by
  have h := P.hpar
  cases hp : P.par <;> rw [hp] at h <;> simp at h <;> simp [sq, h.1]

/-- The rational function $S(P) = X(P)^2 \in K_7(X)$. -/
noncomputable def Pt.sqRat (P : Pt) : RatFunc K7 := (P.qX ^ 2).c0

lemma Pt.sqRat_matches (P : Pt) : MatchesPS P.sqRat (P.X ^ 2) :=
  MatchesQuadF_pure (MatchesQuadF_pow P.hX_match 2) P.qX_sq_c1

lemma Pt.ofRat_sqRat (P : Pt) : QuadF.ofRat P.sqRat = P.qX ^ 2 := by
  ext <;> simp [Pt.sqRat, P.qX_sq_c1]

/-- Origin $O = (0, 1)$. -/
noncomputable def zeroPt : Pt where
  X := 0
  Y := 1
  hX0 := by simp
  hY0 := by simp
  hcurve := by simp
  hX_odd := isOddPS_zero
  hY_even := isEvenPS_one
  hX_half := isHalfO7PS_zero
  hY_half := isHalfO7PS_one
  qX := 0
  qY := 1
  hX_match := MatchesQuadF_zero
  hY_match := MatchesQuadF_one
  par := true
  hpar := ⟨rfl, rfl⟩

/-- Generator $P_1 = (x, y)$. -/
noncomputable def onePt : Pt where
  X := PowerSeries.X
  Y := yPS
  hX0 := by simp
  hY0 := constantCoeff_yPS
  hcurve := yPS_sq
  hX_odd := isOddPS_X
  hY_even := isEvenPS_yPS
  hX_half := isHalfO7PS_X
  hY_half := isHalfO7PS_yPS
  qX := QuadF.ofRat (algebraMap (Polynomial K7) (RatFunc K7) X)
  qY := QuadF.y
  hX_match := MatchesQuadF_ofRat MatchesPS_X
  hY_match := MatchesQuadF_y
  par := false
  hpar := ⟨rfl, rfl⟩

/-- CM generator $P_{-\pi} = (\phi(x), y_\phi(x))$. -/
noncomputable def phiPt : Pt where
  X := phiPS
  Y := yPhiPS
  hX0 := constantCoeff_phiPS
  hY0 := constantCoeff_yPhiPS
  hcurve := phiPS_curve
  hX_odd := isOddPS_phiPS
  hY_even := isEvenPS_yPhiPS
  hX_half := isHalfO7PS_phiPS
  hY_half := isHalfO7PS_yPhiPS
  qX := QuadF.ofRat (algebraMap (Polynomial K7) (RatFunc K7) (C (-piK7) * X) /
    algebraMap (Polynomial K7) (RatFunc K7) (1 + C suK7 * X ^ 2))
  qY := QuadF.ofRat (algebraMap (Polynomial K7) (RatFunc K7) (1 - C suK7 * X ^ 2) /
    algebraMap (Polynomial K7) (RatFunc K7) (1 + C suK7 * X ^ 2) ^ 2) * QuadF.y
  hX_match := by
    apply MatchesQuadF_ofRat
    rw [div_eq_mul_inv]
    apply MatchesPS_mul
    · convert MatchesPS_poly (C (-piK7) * X) using 1
      simp only [Polynomial.coe_mul, Polynomial.coe_C, Polynomial.coe_X]
    · apply MatchesPS_inv (f := 1 + PowerSeries.C suK7 * PowerSeries.X ^ 2)
      · convert MatchesPS_poly (1 + C suK7 * X ^ 2) using 1
        simp only [Polynomial.coe_add, Polynomial.coe_one, Polynomial.coe_mul, Polynomial.coe_C,
          Polynomial.coe_pow, Polynomial.coe_X]
      · exact mul_psInvOfOne _ constantCoeff_one_add_su_X_sq
  hY_match := by
    apply MatchesQuadF_mul _ MatchesQuadF_y
    apply MatchesQuadF_ofRat
    rw [div_eq_mul_inv]
    apply MatchesPS_mul
    · convert MatchesPS_poly (1 - C suK7 * X ^ 2) using 1
      simp only [Polynomial.coe_sub, Polynomial.coe_one, Polynomial.coe_mul, Polynomial.coe_C,
        Polynomial.coe_pow, Polynomial.coe_X]
    · rw [← inv_pow]
      apply MatchesPS_pow
      apply MatchesPS_inv (f := 1 + PowerSeries.C suK7 * PowerSeries.X ^ 2)
      · convert MatchesPS_poly (1 + C suK7 * X ^ 2) using 1
        simp only [Polynomial.coe_add, Polynomial.coe_one, Polynomial.coe_mul, Polynomial.coe_C,
          Polynomial.coe_pow, Polynomial.coe_X]
      · exact mul_psInvOfOne _ constantCoeff_one_add_su_X_sq
  par := false
  hpar := ⟨rfl, by
    simp only [QuadF.mul_c0, QuadF.ofRat_c0, QuadF.ofRat_c1, QuadF.y_c0, QuadF.y_c1,
      mul_zero, zero_mul, add_zero]⟩

/-- Negation $-P = (-X, Y)$. -/
noncomputable def negPt (P : Pt) : Pt where
  X := -P.X
  Y := P.Y
  hX0 := by rw [map_neg, P.hX0, neg_zero]
  hY0 := P.hY0
  hcurve := by rw [neg_sq]; exact P.hcurve
  hX_odd := isOddPS_neg P.hX_odd
  hY_even := P.hY_even
  hX_half := isHalfO7PS_neg P.hX_half
  hY_half := P.hY_half
  qX := -P.qX
  qY := P.qY
  hX_match := MatchesQuadF_neg P.hX_match
  hY_match := P.hY_match
  par := P.par
  hpar := by
    have h := P.hpar
    cases hp : P.par <;> rw [hp] at h <;> simp at h <;> simp [h.1, h.2]

/-- Euler addition $P + Q$ on the Jacobi quartic. -/
noncomputable def addPt (P Q : Pt) : Pt :=
  let D : PowerSeries K7 := 1 - PowerSeries.C uK7 * P.X ^ 2 * Q.X ^ 2
  have hD0 : PowerSeries.constantCoeff D = 1 := by simp [D, P.hX0]
  let Di : PowerSeries K7 := psInvOfOne D hD0
  let X3 : PowerSeries K7 := (P.X * Q.Y + Q.X * P.Y) * Di
  let Y3 : PowerSeries K7 :=
    (P.Y * Q.Y * (1 + PowerSeries.C uK7 * P.X ^ 2 * Q.X ^ 2) -
      P.X * Q.X * (PowerSeries.C (1 + uK7) * (1 + PowerSeries.C uK7 * P.X ^ 2 * Q.X ^ 2) -
        2 * PowerSeries.C uK7 * (P.X ^ 2 + Q.X ^ 2))) * Di ^ 2
  have he := euler_add_ps P.hX0 P.hY0 P.hcurve Q.hX0 Q.hY0 Q.hcurve
  have hD_even : isEvenPS D :=
    isEvenPS_sub isEvenPS_one
      (isEvenPS_mul_even (isEvenPS_mul_even (isEvenPS_C uK7) (isEvenPS_sq_of_odd P.hX_odd))
        (isEvenPS_sq_of_odd Q.hX_odd))
  have hDi_even : isEvenPS Di := isEvenPS_psInvOfOne hD0 hD_even
  have hD_half : isHalfO7PS D :=
    isHalfO7PS_sub isHalfO7PS_one
      (isHalfO7PS_mul (isHalfO7PS_mul (isHalfO7PS_C isHalfO7_uK7) (isHalfO7PS_pow P.hX_half 2))
        (isHalfO7PS_pow Q.hX_half 2))
  have hDi_half : isHalfO7PS Di := isHalfO7PS_psInvOfOne hD0 hD_half
  have hA_even : isEvenPS (1 + PowerSeries.C uK7 * P.X ^ 2 * Q.X ^ 2) :=
    isEvenPS_add isEvenPS_one
      (isEvenPS_mul_even (isEvenPS_mul_even (isEvenPS_C uK7) (isEvenPS_sq_of_odd P.hX_odd))
        (isEvenPS_sq_of_odd Q.hX_odd))
  have hA_half : isHalfO7PS (1 + PowerSeries.C uK7 * P.X ^ 2 * Q.X ^ 2) :=
    isHalfO7PS_add isHalfO7PS_one
      (isHalfO7PS_mul (isHalfO7PS_mul (isHalfO7PS_C isHalfO7_uK7) (isHalfO7PS_pow P.hX_half 2))
        (isHalfO7PS_pow Q.hX_half 2))
  let qD : QuadF := 1 - uQuadF * P.qX ^ 2 * Q.qX ^ 2
  let qX3 : QuadF := (P.qX * Q.qY + Q.qX * P.qY) / qD
  let qY3 : QuadF :=
    (P.qY * Q.qY * (1 + uQuadF * P.qX ^ 2 * Q.qX ^ 2) -
      P.qX * Q.qX * ((1 + uQuadF) * (1 + uQuadF * P.qX ^ 2 * Q.qX ^ 2) -
        2 * uQuadF * (P.qX ^ 2 + Q.qX ^ 2))) / qD ^ 2
  have hqD_c1 : qD.c1 = 0 := by
    simp only [qD, QuadF.sub_c1, QuadF.one_c1, QuadF.mul_c1, QuadF.mul_c0, uQuadF,
      QuadF.ofRat_c0, QuadF.ofRat_c1, P.qX_sq_c1, Q.qX_sq_c1]
    ring
  have hqD_match : MatchesQuadF qD D :=
    MatchesQuadF_sub MatchesQuadF_one
      (MatchesQuadF_mul (MatchesQuadF_mul MatchesQuadF_uQuadF (MatchesQuadF_pow P.hX_match 2))
        (MatchesQuadF_pow Q.hX_match 2))
  have hqD2_c1 : (qD ^ 2).c1 = 0 := by simp [sq, hqD_c1]
  have hqD2_match : MatchesQuadF (qD ^ 2) (D ^ 2) := MatchesQuadF_pow hqD_match 2
  have hDDi : D * Di = 1 := mul_psInvOfOne D hD0
  have hD2Di2 : D ^ 2 * Di ^ 2 = 1 := by rw [← mul_pow, hDDi, one_pow]
  { X := X3
    Y := Y3
    hX0 := he.1
    hY0 := he.2.1
    hcurve := he.2.2.1
    hX_odd := isOddPS_mul_even
      (isOddPS_add (isOddPS_mul_even P.hX_odd Q.hY_even) (isOddPS_mul_even Q.hX_odd P.hY_even))
      hDi_even
    hY_even := isEvenPS_mul_even
      (isEvenPS_sub
        (isEvenPS_mul_even (isEvenPS_mul_even P.hY_even Q.hY_even) hA_even)
        (isEvenPS_mul_even (isOddPS_mul_odd P.hX_odd Q.hX_odd)
          (isEvenPS_sub
            (isEvenPS_mul_even (isEvenPS_C (1 + uK7)) hA_even)
            (isEvenPS_mul_even
              (isEvenPS_mul_even
                (by rw [show (2 : PowerSeries K7) = PowerSeries.C 2 from (map_ofNat PowerSeries.C 2).symm]
                    exact isEvenPS_C 2)
                (isEvenPS_C uK7))
              (isEvenPS_add (isEvenPS_sq_of_odd P.hX_odd) (isEvenPS_sq_of_odd Q.hX_odd))))))
      (isEvenPS_sq_of_even hDi_even)
    hX_half := isHalfO7PS_mul
      (isHalfO7PS_add (isHalfO7PS_mul P.hX_half Q.hY_half) (isHalfO7PS_mul Q.hX_half P.hY_half))
      hDi_half
    hY_half := isHalfO7PS_mul
      (isHalfO7PS_sub
        (isHalfO7PS_mul (isHalfO7PS_mul P.hY_half Q.hY_half) hA_half)
        (isHalfO7PS_mul (isHalfO7PS_mul P.hX_half Q.hX_half)
          (isHalfO7PS_sub
            (isHalfO7PS_mul (isHalfO7PS_C (isHalfO7_add isHalfO7_one isHalfO7_uK7)) hA_half)
            (isHalfO7PS_mul
              (isHalfO7PS_mul
                (by rw [show (2 : PowerSeries K7) = PowerSeries.C 2 from (map_ofNat PowerSeries.C 2).symm]
                    exact isHalfO7PS_C (isHalfO7_natCast 2))
                (isHalfO7PS_C isHalfO7_uK7))
              (isHalfO7PS_add (isHalfO7PS_pow P.hX_half 2) (isHalfO7PS_pow Q.hX_half 2))))))
      (isHalfO7PS_pow hDi_half 2)
    qX := qX3
    qY := qY3
    hX_match := MatchesQuadF_div_pure
      (MatchesQuadF_add (MatchesQuadF_mul P.hX_match Q.hY_match)
        (MatchesQuadF_mul Q.hX_match P.hY_match))
      hqD_match hqD_c1 hDDi
    hY_match := by
      have hC1u : PowerSeries.C (1 + uK7) = 1 + PowerSeries.C uK7 := by rw [map_add, map_one]
      have h2m : MatchesQuadF (2 : QuadF) (2 : PowerSeries K7) := by
        rw [show (2 : QuadF) = 1 + 1 by norm_num, show (2 : PowerSeries K7) = 1 + 1 by norm_num]
        exact MatchesQuadF_add MatchesQuadF_one MatchesQuadF_one
      have hY3_eq : Y3 =
          (P.Y * Q.Y * (1 + PowerSeries.C uK7 * P.X ^ 2 * Q.X ^ 2) -
            P.X * Q.X * ((1 + PowerSeries.C uK7) * (1 + PowerSeries.C uK7 * P.X ^ 2 * Q.X ^ 2) -
              2 * PowerSeries.C uK7 * (P.X ^ 2 + Q.X ^ 2))) * Di ^ 2 := by
        simp only [Y3, hC1u]
      rw [hY3_eq]
      exact MatchesQuadF_div_pure
        (MatchesQuadF_sub
          (MatchesQuadF_mul (MatchesQuadF_mul P.hY_match Q.hY_match)
            (MatchesQuadF_add MatchesQuadF_one
              (MatchesQuadF_mul (MatchesQuadF_mul MatchesQuadF_uQuadF (MatchesQuadF_pow P.hX_match 2))
                (MatchesQuadF_pow Q.hX_match 2))))
          (MatchesQuadF_mul (MatchesQuadF_mul P.hX_match Q.hX_match)
            (MatchesQuadF_sub
              (MatchesQuadF_mul (MatchesQuadF_add MatchesQuadF_one MatchesQuadF_uQuadF)
                (MatchesQuadF_add MatchesQuadF_one
                  (MatchesQuadF_mul (MatchesQuadF_mul MatchesQuadF_uQuadF (MatchesQuadF_pow P.hX_match 2))
                    (MatchesQuadF_pow Q.hX_match 2))))
              (MatchesQuadF_mul (MatchesQuadF_mul h2m MatchesQuadF_uQuadF)
                (MatchesQuadF_add (MatchesQuadF_pow P.hX_match 2) (MatchesQuadF_pow Q.hX_match 2))))))
        hqD2_match hqD2_c1 hD2Di2
    par := (P.par == Q.par)
    hpar := by
      have hqD_inv_c1 : (qD⁻¹).c1 = 0 := by
        have hqD_eq : qD = QuadF.ofRat qD.c0 := by ext <;> simp [hqD_c1]
        rw [hqD_eq, QuadF.inv_ofRat]; rfl
      have hqD2_inv_c1 : ((qD ^ 2)⁻¹).c1 = 0 := by
        have hqD2_eq : qD ^ 2 = QuadF.ofRat (qD ^ 2).c0 := by ext <;> simp [hqD2_c1]
        rw [hqD2_eq, QuadF.inv_ofRat]; rfl
      have hA_c1 : (1 + uQuadF * P.qX ^ 2 * Q.qX ^ 2).c1 = 0 := by
        simp only [QuadF.add_c1, QuadF.one_c1, QuadF.mul_c1, QuadF.mul_c0, uQuadF,
          QuadF.ofRat_c0, QuadF.ofRat_c1, P.qX_sq_c1, Q.qX_sq_c1]
        ring
      have hB_c1 : ((1 + uQuadF) * (1 + uQuadF * P.qX ^ 2 * Q.qX ^ 2) -
          2 * uQuadF * (P.qX ^ 2 + Q.qX ^ 2)).c1 = 0 := by
        simp only [QuadF.sub_c1, QuadF.mul_c1, QuadF.add_c1, QuadF.one_c1, QuadF.ofNat_c1,
          uQuadF, QuadF.ofRat_c1, P.qX_sq_c1, Q.qX_sq_c1]
        ring
      have hP := P.hpar
      have hQ := Q.hpar
      cases hPp : P.par <;> cases hQp : Q.par <;> simp [hPp, hQp] at hP hQ ⊢
      · obtain ⟨hPx, hPy⟩ := hP; obtain ⟨hQx, hQy⟩ := hQ
        refine ⟨?_, ?_⟩
        · simp only [qX3, div_eq_mul_inv, QuadF.mul_c0, QuadF.add_c0, QuadF.add_c1,
            hPx, hPy, hQx, hQy, hqD_inv_c1]; ring
        · simp only [qY3, div_eq_mul_inv, QuadF.mul_c1, QuadF.sub_c1, QuadF.mul_c0,
            hPx, hPy, hQx, hQy, hA_c1, hB_c1, hqD2_inv_c1]; ring
      · obtain ⟨hPx, hPy⟩ := hP; obtain ⟨hQx, hQy⟩ := hQ
        refine ⟨?_, ?_⟩
        · simp only [qX3, div_eq_mul_inv, QuadF.mul_c1, QuadF.add_c1,
            hPx, hPy, hQx, hQy, hqD_inv_c1]; ring
        · simp only [qY3, div_eq_mul_inv, QuadF.mul_c0, QuadF.sub_c0, QuadF.sub_c1,
            QuadF.mul_c1, hPx, hPy, hQx, hQy, hA_c1, hB_c1, hqD2_inv_c1]; ring
      · obtain ⟨hPx, hPy⟩ := hP; obtain ⟨hQx, hQy⟩ := hQ
        refine ⟨?_, ?_⟩
        · simp only [qX3, div_eq_mul_inv, QuadF.mul_c1, QuadF.add_c1,
            hPx, hPy, hQx, hQy, hqD_inv_c1]; ring
        · simp only [qY3, div_eq_mul_inv, QuadF.mul_c0, QuadF.sub_c0, QuadF.sub_c1,
            QuadF.mul_c1, hPx, hPy, hQx, hQy, hA_c1, hB_c1, hqD2_inv_c1]; ring
      · obtain ⟨hPx, hPy⟩ := hP; obtain ⟨hQx, hQy⟩ := hQ
        refine ⟨?_, ?_⟩
        · simp only [qX3, div_eq_mul_inv, QuadF.mul_c0, QuadF.add_c0, QuadF.add_c1,
            hPx, hPy, hQx, hQy, hqD_inv_c1]; ring
        · simp only [qY3, div_eq_mul_inv, QuadF.mul_c1, QuadF.sub_c1, QuadF.mul_c0,
            hPx, hPy, hQx, hQy, hA_c1, hB_c1, hqD2_inv_c1]; ring }

lemma subst_Lu_zeroPt : PowerSeries.subst zeroPt.X Lu = 0 := by
  exact PowerSeries.subst_zero_of_constantCoeff_zero constantCoeff_Lu

lemma subst_Lu_onePt : PowerSeries.subst onePt.X Lu = Lu := by
  exact PowerSeries.X_subst Lu

lemma subst_Lu_phiPt : PowerSeries.subst phiPt.X Lu = PowerSeries.C (-piK7) * Lu :=
  subst_phiPS_Lu

lemma subst_Lu_negPt (P : Pt) :
    PowerSeries.subst (negPt P).X Lu = -PowerSeries.subst P.X Lu :=
  subst_neg_Lu P.hX0

lemma subst_Lu_addPt (P Q : Pt) :
    PowerSeries.subst (addPt P Q).X Lu =
      PowerSeries.subst P.X Lu + PowerSeries.subst Q.X Lu :=
  (euler_add_ps P.hX0 P.hY0 P.hcurve Q.hX0 Q.hY0 Q.hcurve).2.2.2

/-- Natural-number scalar multiplication on `Pt`. -/
noncomputable def nsmulPt : ℕ → Pt → Pt
  | 0, _ => zeroPt
  | n + 1, P => addPt (nsmulPt n P) P

/-- Integer scalar multiplication on `Pt`. -/
noncomputable def zsmulPt : ℤ → Pt → Pt
  | Int.ofNat n, P => nsmulPt n P
  | Int.negSucc n, P => negPt (nsmulPt (n + 1) P)

/-- The CM point $[a + b(-\pi)] \in \mathrm{Pt}$ for $(a, b) \in \mathbb{Z}^2$. -/
noncomputable def pt (a b : ℤ) : Pt :=
  addPt (zsmulPt a onePt) (zsmulPt b phiPt)

lemma subst_Lu_nsmulPt (n : ℕ) (P : Pt) :
    PowerSeries.subst (nsmulPt n P).X Lu = PowerSeries.C (n : K7) * PowerSeries.subst P.X Lu := by
  induction n with
  | zero => simp [nsmulPt, subst_Lu_zeroPt]
  | succ n ih =>
    simp only [nsmulPt, subst_Lu_addPt, ih, Nat.cast_add, Nat.cast_one, map_add, map_one]
    ring

lemma subst_Lu_zsmulPt (z : ℤ) (P : Pt) :
    PowerSeries.subst (zsmulPt z P).X Lu = PowerSeries.C (z : K7) * PowerSeries.subst P.X Lu := by
  cases z with
  | ofNat n =>
    simpa [zsmulPt] using subst_Lu_nsmulPt n P
  | negSucc n =>
    simp only [zsmulPt, subst_Lu_negPt, subst_Lu_nsmulPt, Int.cast_negSucc, map_neg,
      Nat.cast_add, Nat.cast_one]
    ring

lemma subst_Lu_pt (a b : ℤ) :
    PowerSeries.subst (pt a b).X Lu = PowerSeries.C ((a : K7) - (b : K7) * piK7) * Lu := by
  unfold pt
  rw [subst_Lu_addPt, subst_Lu_zsmulPt, subst_Lu_zsmulPt, subst_Lu_onePt, subst_Lu_phiPt]
  simp only [map_sub, map_mul, map_neg]
  ring

lemma pt_X_eq_of_Lu_eq {P Q : Pt}
    (h : PowerSeries.subst P.X Lu = PowerSeries.subst Q.X Lu) : P.X = Q.X :=
  subst_Lu_injective P.hX0 Q.hX0 h

lemma pt_sqRat_eq_of_Lu_eq {P Q : Pt}
    (h : PowerSeries.subst P.X Lu = PowerSeries.subst Q.X Lu) : P.sqRat = Q.sqRat := by
  have hX : P.X = Q.X := pt_X_eq_of_Lu_eq h
  have h1 := P.sqRat_matches
  rw [hX] at h1
  exact MatchesPS_unique_rat h1 Q.sqRat_matches

lemma pt_add_sqRat (a1 b1 a2 b2 : ℤ) :
    (pt (a1 + a2) (b1 + b2)).sqRat = (addPt (pt a1 b1) (pt a2 b2)).sqRat := by
  apply pt_sqRat_eq_of_Lu_eq
  rw [subst_Lu_pt, subst_Lu_addPt, subst_Lu_pt, subst_Lu_pt]
  simp only [Int.cast_add, map_add, map_sub, map_mul]
  ring

lemma pt_sub_sqRat (a1 b1 a2 b2 : ℤ) :
    (pt (a1 - a2) (b1 - b2)).sqRat = (addPt (pt a1 b1) (negPt (pt a2 b2))).sqRat := by
  apply pt_sqRat_eq_of_Lu_eq
  rw [subst_Lu_pt, subst_Lu_addPt, subst_Lu_negPt, subst_Lu_pt, subst_Lu_pt]
  simp only [Int.cast_sub, map_sub, map_mul]
  ring

lemma pt_neg_sqRat (a b : ℤ) : (pt (-a) (-b)).sqRat = (pt a b).sqRat := by
  have h1 : (pt (-a) (-b)).sqRat = (negPt (pt a b)).sqRat := by
    apply pt_sqRat_eq_of_Lu_eq
    rw [subst_Lu_pt, subst_Lu_negPt, subst_Lu_pt]
    simp only [Int.cast_neg, map_sub, map_neg, map_mul]
    ring
  rw [h1]
  simp [Pt.sqRat, negPt]

/-- Parity invariant: `(pt a b).par = decide ((a + b) % 2 = 0)`, so when $a + b$ is odd,
`(pt a b).qX.c1 = 0` (`X` is a pure rational function). -/
lemma nsmulPt_par_of_false (n : ℕ) {P : Pt} (hP : P.par = false) :
    (nsmulPt n P).par = decide (n % 2 = 0) := by
  induction n with
  | zero => rfl
  | succ n ih =>
    change ((nsmulPt n P).par == P.par) = decide ((n + 1) % 2 = 0)
    rw [ih, hP]
    by_cases hn : n % 2 = 0
    · have hn1 : (n + 1) % 2 ≠ 0 := by omega
      simp [hn, hn1]
    · have hn1 : (n + 1) % 2 = 0 := by omega
      simp [hn, hn1]

lemma zsmulPt_par_of_false (z : ℤ) {P : Pt} (hP : P.par = false) :
    (zsmulPt z P).par = decide (z % 2 = 0) := by
  cases z with
  | ofNat n =>
    change (nsmulPt n P).par = decide ((n : ℤ) % 2 = 0)
    rw [nsmulPt_par_of_false n hP]
    have hiff : ((n : ℤ) % 2 = 0) ↔ (n % 2 = 0) := by omega
    simp only [hiff]
  | negSucc n =>
    change (nsmulPt (n + 1) P).par = decide ((Int.negSucc n) % 2 = 0)
    rw [nsmulPt_par_of_false (n + 1) hP]
    have hiff : ((Int.negSucc n) % 2 = 0) ↔ ((n + 1) % 2 = 0) := by
      rw [Int.negSucc_eq]; omega
    simp only [hiff]

lemma pt_par (a b : ℤ) : (pt a b).par = decide ((a + b) % 2 = 0) := by
  change ((zsmulPt a onePt).par == (zsmulPt b phiPt).par) = decide ((a + b) % 2 = 0)
  rw [zsmulPt_par_of_false a rfl, zsmulPt_par_of_false b rfl]
  by_cases ha : a % 2 = 0 <;> by_cases hb : b % 2 = 0
  · have : (a + b) % 2 = 0 := by omega
    simp [ha, hb, this]
  · have : (a + b) % 2 ≠ 0 := by omega
    simp [ha, hb, this]
  · have : (a + b) % 2 ≠ 0 := by omega
    simp [ha, hb, this]
  · have : (a + b) % 2 = 0 := by omega
    simp [ha, hb, this]

lemma pt_qX_c1_eq_zero_of_odd_add {a b : ℤ} (hodd : (a + b) % 2 ≠ 0) :
    (pt a b).qX.c1 = 0 := by
  have hp := (pt a b).hpar
  rw [pt_par, decide_eq_false hodd] at hp
  exact hp.1

/-! ### Part C2: Exact Jacobi Height Parallelogram Law `rfHeight (pt a b).sqRat = 2(a^2 - ab + 2b^2)` -/

/-- Jacobi's exact sum and product formulas for $S(P + Q)$ and $S(P - Q)$ in `RatFunc K7`. -/
lemma jacobi_sum_mul_sqRat (P Q : Pt) :
    let sP := P.sqRat
    let sQ := Q.sqRat
    let uR : RatFunc K7 := algebraMap (Polynomial K7) (RatFunc K7) (C uK7)
    (addPt P Q).sqRat + (addPt P (negPt Q)).sqRat =
      2 * ((sP + sQ) * (1 + uR * sP * sQ) - 2 * (1 + uR) * sP * sQ) /
        (1 - uR * sP * sQ) ^ 2 ∧
    (addPt P Q).sqRat * (addPt P (negPt Q)).sqRat =
      (sP - sQ) ^ 2 / (1 - uR * sP * sQ) ^ 2 := by
  intro sP sQ uR
  set D : PowerSeries K7 := 1 - PowerSeries.C uK7 * P.X ^ 2 * Q.X ^ 2
  have hD0 : PowerSeries.constantCoeff D = 1 := by simp [D, P.hX0]
  set Di : PowerSeries K7 := psInvOfOne D hD0
  have hDDi : D * Di = 1 := mul_psInvOfOne D hD0
  have hD2_inv : D ^ 2 * Di ^ 2 = 1 := by rw [← mul_pow, hDDi, one_pow]
  have hD_match : MatchesPS (1 - uR * sP * sQ) D :=
    MatchesPS_sub MatchesPS_one
      (MatchesPS_mul (MatchesPS_mul (MatchesPS_C uK7) P.sqRat_matches) Q.sqRat_matches)
  have hDi2_match : MatchesPS ((1 - uR * sP * sQ) ^ 2)⁻¹ (Di ^ 2) :=
    MatchesPS_inv (MatchesPS_pow hD_match 2) hD2_inv
  have hXadd : (addPt P Q).X = (P.X * Q.Y + Q.X * P.Y) * Di := rfl
  have hXsub : (addPt P (negPt Q)).X = (P.X * Q.Y - Q.X * P.Y) * Di := by
    have hpsInv_eq : ∀ {D1 D2 : PowerSeries K7}
        (h1 : PowerSeries.constantCoeff D1 = 1) (h2 : PowerSeries.constantCoeff D2 = 1),
        D1 = D2 → psInvOfOne D1 h1 = psInvOfOne D2 h2 := by
      intro D1 D2 h1 h2 heq; subst heq; rfl
    have hDneg : (1 - PowerSeries.C uK7 * P.X ^ 2 * (-Q.X) ^ 2 : PowerSeries K7) = D := by
      simp only [D, neg_sq]
    have hDi_eq : psInvOfOne (1 - PowerSeries.C uK7 * P.X ^ 2 * (-Q.X) ^ 2) (by simp [P.hX0]) = Di :=
      hpsInv_eq _ hD0 hDneg
    have hdef : (addPt P (negPt Q)).X =
        (P.X * Q.Y + (-Q.X) * P.Y) *
          psInvOfOne (1 - PowerSeries.C uK7 * P.X ^ 2 * (-Q.X) ^ 2) (by simp [P.hX0]) := rfl
    rw [hdef, hDi_eq]; ring
  have hsum_ps : (addPt P Q).X ^ 2 + (addPt P (negPt Q)).X ^ 2 =
      (2 * ((P.X ^ 2 + Q.X ^ 2) * (1 + PowerSeries.C uK7 * P.X ^ 2 * Q.X ^ 2) -
        2 * (1 + PowerSeries.C uK7) * P.X ^ 2 * Q.X ^ 2)) * Di ^ 2 := by
    rw [hXadd, hXsub]
    calc ((P.X * Q.Y + Q.X * P.Y) * Di) ^ 2 + ((P.X * Q.Y - Q.X * P.Y) * Di) ^ 2
        = 2 * (P.X ^ 2 * Q.Y ^ 2 + Q.X ^ 2 * P.Y ^ 2) * Di ^ 2 := by ring
      _ = 2 * (P.X ^ 2 * ((1 - Q.X ^ 2) * (1 - PowerSeries.C uK7 * Q.X ^ 2)) +
            Q.X ^ 2 * ((1 - P.X ^ 2) * (1 - PowerSeries.C uK7 * P.X ^ 2))) * Di ^ 2 := by
            rw [P.hcurve, Q.hcurve]
      _ = _ := by ring
  have hmul_ps : (addPt P Q).X ^ 2 * (addPt P (negPt Q)).X ^ 2 =
      (P.X ^ 2 - Q.X ^ 2) ^ 2 * Di ^ 2 := by
    rw [hXadd, hXsub]
    calc ((P.X * Q.Y + Q.X * P.Y) * Di) ^ 2 * ((P.X * Q.Y - Q.X * P.Y) * Di) ^ 2
        = (P.X ^ 2 * Q.Y ^ 2 - Q.X ^ 2 * P.Y ^ 2) ^ 2 * Di ^ 4 := by ring
      _ = (P.X ^ 2 * ((1 - Q.X ^ 2) * (1 - PowerSeries.C uK7 * Q.X ^ 2)) -
            Q.X ^ 2 * ((1 - P.X ^ 2) * (1 - PowerSeries.C uK7 * P.X ^ 2))) ^ 2 * Di ^ 4 := by
            rw [P.hcurve, Q.hcurve]
      _ = (P.X ^ 2 - Q.X ^ 2) ^ 2 * (D * Di) ^ 2 * Di ^ 2 := by simp only [D]; ring
      _ = (P.X ^ 2 - Q.X ^ 2) ^ 2 * Di ^ 2 := by rw [hDDi, one_pow, mul_one]
  have h2_match : MatchesPS (2 : RatFunc K7) (2 : PowerSeries K7) := by
    rw [show (2 : RatFunc K7) = 1 + 1 by norm_num, show (2 : PowerSeries K7) = 1 + 1 by norm_num]
    exact MatchesPS_add MatchesPS_one MatchesPS_one
  constructor
  · apply MatchesPS_unique_rat (MatchesPS_add (addPt P Q).sqRat_matches (addPt P (negPt Q)).sqRat_matches)
    rw [hsum_ps, div_eq_mul_inv]
    exact MatchesPS_mul
      (MatchesPS_mul h2_match
        (MatchesPS_sub
          (MatchesPS_mul (MatchesPS_add P.sqRat_matches Q.sqRat_matches)
            (MatchesPS_add MatchesPS_one
              (MatchesPS_mul (MatchesPS_mul (MatchesPS_C uK7) P.sqRat_matches) Q.sqRat_matches)))
          (MatchesPS_mul (MatchesPS_mul (MatchesPS_mul h2_match
            (MatchesPS_add MatchesPS_one (MatchesPS_C uK7))) P.sqRat_matches) Q.sqRat_matches)))
      hDi2_match
  · apply MatchesPS_unique_rat (MatchesPS_mul (addPt P Q).sqRat_matches (addPt P (negPt Q)).sqRat_matches)
    rw [hmul_ps, div_eq_mul_inv]
    exact MatchesPS_mul (MatchesPS_pow (MatchesPS_sub P.sqRat_matches Q.sqRat_matches) 2) hDi2_match

/-- Core 8-line algebraic engine proving BOTH triple-coprimality (`q ∤ D0, S0, P0`) AND
exact leading degree (`max(deg D0, deg S0, deg P0) = 2 d1 + 2 d2`) for Jacobi's height law! -/
private lemma jacobi_triple_coprime (A1 B1 A2 B2 : Polynomial K7)
    (hc1 : IsCoprime A1 B1) (hc2 : IsCoprime A2 B2) :
    let D0 := (B1 * B2 - C uK7 * A1 * A2) ^ 2
    let S0 := 2 * ((A1 * B2 + A2 * B1) * (B1 * B2 + C uK7 * A1 * A2) -
      2 * (1 + C uK7) * A1 * A2 * B1 * B2)
    let P0 := (A1 * B2 - A2 * B1) ^ 2
    ∀ q : Polynomial K7, Irreducible q → q ∣ D0 → q ∣ S0 → q ∣ P0 → False := by
  intro D0 S0 P0 q hq hqD hqS hqP
  have hqp : Prime q := UniqueFactorizationMonoid.irreducible_iff_prime.mp hq
  have ht1 : q ∣ B1 * B2 - C uK7 * A1 * A2 := hqp.dvd_of_dvd_pow hqD
  have ht2 : q ∣ A1 * B2 - A2 * B1 := hqp.dvd_of_dvd_pow hqP
  have hCu_ne : C uK7 ≠ (0 : Polynomial K7) := Polynomial.C_ne_zero.mpr uK7_ne_zero
  have hq_not_Cu : ¬ q ∣ C uK7 := fun hd =>
    hq.not_isUnit (isUnit_of_dvd_unit hd (Polynomial.isUnit_C.mpr (isUnit_iff_ne_zero.mpr uK7_ne_zero)))
  have hq_not_B1 : ¬ q ∣ B1 := by
    intro hB1
    have hq_uA1A2 : q ∣ C uK7 * A1 * A2 := by
      have : C uK7 * A1 * A2 = B1 * B2 - (B1 * B2 - C uK7 * A1 * A2) := by ring
      rw [this]; exact dvd_sub (dvd_mul_of_dvd_left hB1 B2) ht1
    have hq_A1A2 : q ∣ A1 * A2 := by
      rw [mul_assoc] at hq_uA1A2
      exact (hqp.dvd_or_dvd hq_uA1A2).resolve_left hq_not_Cu
    have hq_not_A1 : ¬ q ∣ A1 := fun hA1 => hq.not_isUnit (hc1.isUnit_of_dvd' hA1 hB1)
    have hq_A2 : q ∣ A2 := (hqp.dvd_or_dvd hq_A1A2).resolve_left hq_not_A1
    have hq_A1B2 : q ∣ A1 * B2 := by
      have : A1 * B2 = (A1 * B2 - A2 * B1) + A2 * B1 := by ring
      rw [this]; exact dvd_add ht2 (dvd_mul_of_dvd_right hB1 A2)
    have hq_B2 : q ∣ B2 := (hqp.dvd_or_dvd hq_A1B2).resolve_left hq_not_A1
    exact hq.not_isUnit (hc2.isUnit_of_dvd' hq_A2 hq_B2)
  have hq_not_B2 : ¬ q ∣ B2 := by
    intro hB2
    have hq_uA1A2 : q ∣ C uK7 * A1 * A2 := by
      have : C uK7 * A1 * A2 = B1 * B2 - (B1 * B2 - C uK7 * A1 * A2) := by ring
      rw [this]; exact dvd_sub (dvd_mul_of_dvd_right hB2 B1) ht1
    have hq_A1A2 : q ∣ A1 * A2 := by
      rw [mul_assoc] at hq_uA1A2
      exact (hqp.dvd_or_dvd hq_uA1A2).resolve_left hq_not_Cu
    have hq_not_A2 : ¬ q ∣ A2 := fun hA2 => hq.not_isUnit (hc2.isUnit_of_dvd' hA2 hB2)
    have hq_A1 : q ∣ A1 := (hqp.dvd_or_dvd hq_A1A2).resolve_right hq_not_A2
    have hq_A2B1 : q ∣ A2 * B1 := by
      have : A2 * B1 = A1 * B2 - (A1 * B2 - A2 * B1) := by ring
      rw [this]; exact dvd_sub (dvd_mul_of_dvd_right hB2 A1) ht2
    have hq_B1 : q ∣ B1 := (hqp.dvd_or_dvd hq_A2B1).resolve_left hq_not_A2
    exact hq.not_isUnit (hc1.isUnit_of_dvd' hq_A1 hq_B1)
  have hq_not_A1 : ¬ q ∣ A1 := by
    intro hA1
    have hq_B1B2 : q ∣ B1 * B2 := by
      have : B1 * B2 = (B1 * B2 - C uK7 * A1 * A2) + C uK7 * A1 * A2 := by ring
      rw [this]; exact dvd_add ht1 (dvd_mul_of_dvd_left (dvd_mul_of_dvd_right hA1 _) _)
    exact (hqp.dvd_or_dvd hq_B1B2).elim hq_not_B1 hq_not_B2
  have hq_not_A2 : ¬ q ∣ A2 := by
    intro hA2
    have hq_B1B2 : q ∣ B1 * B2 := by
      have : B1 * B2 = (B1 * B2 - C uK7 * A1 * A2) + C uK7 * A1 * A2 := by ring
      rw [this]; exact dvd_add ht1 (dvd_mul_of_dvd_right hA2 _)
    exact (hqp.dvd_or_dvd hq_B1B2).elim hq_not_B1 hq_not_B2
  -- Key identity 1: A1 * (B2^2 - u A2^2) = A2 * t1 + B2 * t2 => q ∣ B2^2 - u A2^2
  have hB2_sq : q ∣ B2 ^ 2 - C uK7 * A2 ^ 2 := by
    have hid : A1 * (B2 ^ 2 - C uK7 * A2 ^ 2) =
        A2 * (B1 * B2 - C uK7 * A1 * A2) + B2 * (A1 * B2 - A2 * B1) := by ring
    have hd : q ∣ A1 * (B2 ^ 2 - C uK7 * A2 ^ 2) := by
      rw [hid]; exact dvd_add (dvd_mul_of_dvd_right ht1 A2) (dvd_mul_of_dvd_right ht2 B2)
    exact (hqp.dvd_or_dvd hd).resolve_left hq_not_A1
  -- Key identity 2: S0 - 4 * A1 * B1 * B2 * (2 * B2 - (1 + u) * A2) is a combination of t1, t2!
  have hlin : q ∣ 2 * B2 - (1 + C uK7) * A2 := by
    have hid : (4 : Polynomial K7) * A1 * B1 * B2 * (2 * B2 - (1 + C uK7) * A2) =
        S0 + 2 * (A1 * B2 + A2 * B1) * (B1 * B2 - C uK7 * A1 * A2) +
          4 * B1 * B2 * (A1 * B2 - A2 * B1) := by
      simp only [S0]; ring
    have hd : q ∣ (4 : Polynomial K7) * A1 * B1 * B2 * (2 * B2 - (1 + C uK7) * A2) := by
      rw [hid]
      exact dvd_add (dvd_add hqS (dvd_mul_of_dvd_right ht1 _)) (dvd_mul_of_dvd_right ht2 _)
    have hq_not_4 : ¬ q ∣ (4 : Polynomial K7) := by
      have h4u : IsUnit (4 : Polynomial K7) := by
        rw [show (4 : Polynomial K7) = C (4 : K7) from (map_ofNat C 4).symm]
        exact Polynomial.isUnit_C.mpr (isUnit_iff_ne_zero.mpr (by
          intro h0; have := congrArg QuadNeg7.re h0; simp at this))
      exact fun h => hq.not_isUnit (isUnit_of_dvd_unit h h4u)
    have h1 := (hqp.dvd_or_dvd hd).resolve_left
      (fun h => (hqp.dvd_or_dvd h).elim
        (fun h => (hqp.dvd_or_dvd h).elim
          (fun h => (hqp.dvd_or_dvd h).elim hq_not_4 hq_not_A1)
          hq_not_B1)
        hq_not_B2)
    exact h1
  -- Key identity 3: (2 B2 - (1+u) A2)(2 B2 + (1+u) A2) - 4 (B2^2 - u A2^2) = -(1 - u)^2 * A2^2!
  have hfinal : q ∣ C (-(1 - uK7) ^ 2) * A2 ^ 2 := by
    have hid : C (-(1 - uK7) ^ 2) * A2 ^ 2 =
        (2 * B2 + (1 + C uK7) * A2) * (2 * B2 - (1 + C uK7) * A2) -
          4 * (B2 ^ 2 - C uK7 * A2 ^ 2) := by
      simp only [map_neg, map_pow, map_sub, map_one]; ring
    rw [hid]
    exact dvd_sub (dvd_mul_of_dvd_right hlin _) (dvd_mul_of_dvd_right hB2_sq _)
  have hc_ne : -(1 - uK7) ^ 2 ≠ 0 := by
    intro h0
    have h1 : (1 - uK7) ^ 2 = 0 := neg_eq_zero.mp h0
    exact uK7_ne_one (sub_eq_zero.mp (sq_eq_zero_iff.mp h1)).symm
  have hq_not_c : ¬ q ∣ C (-(1 - uK7) ^ 2) := fun hd =>
    hq.not_isUnit (isUnit_of_dvd_unit hd (Polynomial.isUnit_C.mpr (isUnit_iff_ne_zero.mpr hc_ne)))
  have hq_A2sq : q ∣ A2 ^ 2 := (hqp.dvd_or_dvd hfinal).resolve_left hq_not_c
  exact hq_not_A2 (hqp.dvd_of_dvd_pow hq_A2sq)

private lemma jacobi_triple_deg (A1 B1 A2 B2 : Polynomial K7) (hB1 : B1 ≠ 0) (hB2 : B2 ≠ 0) :
    let D0 := (B1 * B2 - C uK7 * A1 * A2) ^ 2
    let S0 := 2 * ((A1 * B2 + A2 * B1) * (B1 * B2 + C uK7 * A1 * A2) -
      2 * (1 + C uK7) * A1 * A2 * B1 * B2)
    let P0 := (A1 * B2 - A2 * B1) ^ 2
    max (max D0.natDegree S0.natDegree) P0.natDegree =
      2 * max A1.natDegree B1.natDegree + 2 * max A2.natDegree B2.natDegree := by
  intro D0 S0 P0
  set d1 := max A1.natDegree B1.natDegree
  set d2 := max A2.natDegree B2.natDegree
  set M := 2 * d1 + 2 * d2
  have hA1_le : A1.natDegree ≤ d1 := le_max_left _ _
  have hB1_le : B1.natDegree ≤ d1 := le_max_right _ _
  have hA2_le : A2.natDegree ≤ d2 := le_max_left _ _
  have hB2_le : B2.natDegree ≤ d2 := le_max_right _ _
  -- Helper: coeff of product at sum of degree bounds
  have hcoeff_mul : ∀ (p q : Polynomial K7) (m n : ℕ),
      p.natDegree ≤ m → q.natDegree ≤ n →
        (p * q).coeff (m + n) = p.coeff m * q.coeff n := by
    intro p q m n hp hq
    rw [Polynomial.coeff_mul]
    rw [Finset.sum_eq_single (m, n)]
    · intro ab hab hne
      have hsum := Finset.mem_antidiagonal.mp hab
      have hlt : ab.1 > m ∨ ab.2 > n := by
        by_contra h
        push Not at h
        apply hne
        ext <;> dsimp <;> omega
      rcases hlt with h1 | h2
      · rw [Polynomial.coeff_eq_zero_of_natDegree_lt (lt_of_le_of_lt hp h1), zero_mul]
      · rw [Polynomial.coeff_eq_zero_of_natDegree_lt (lt_of_le_of_lt hq h2), mul_zero]
    · intro hm; exfalso; exact hm (Finset.mem_antidiagonal.mpr rfl)
  -- Upper bounds on natDegree of D0, S0, P0:
  have hdeg_B1B2 : (B1 * B2).natDegree ≤ d1 + d2 :=
    le_trans Polynomial.natDegree_mul_le (by omega)
  have hdeg_A1A2 : (A1 * A2).natDegree ≤ d1 + d2 :=
    le_trans Polynomial.natDegree_mul_le (by omega)
  have hdeg_uA1A2 : (C uK7 * A1 * A2).natDegree ≤ d1 + d2 := by
    rw [mul_assoc]
    exact le_trans (Polynomial.natDegree_C_mul_le uK7 (A1 * A2)) hdeg_A1A2
  have hdeg_A1B2 : (A1 * B2).natDegree ≤ d1 + d2 :=
    le_trans Polynomial.natDegree_mul_le (by omega)
  have hdeg_A2B1 : (A2 * B1).natDegree ≤ d1 + d2 :=
    le_trans Polynomial.natDegree_mul_le (by omega)
  have hdeg_D0_le : D0.natDegree ≤ M := by
    dsimp only [D0]
    have h1 : (B1 * B2 - C uK7 * A1 * A2).natDegree ≤ d1 + d2 :=
      le_trans (Polynomial.natDegree_sub_le _ _) (max_le hdeg_B1B2 hdeg_uA1A2)
    calc ((B1 * B2 - C uK7 * A1 * A2) ^ 2).natDegree
        ≤ 2 * (B1 * B2 - C uK7 * A1 * A2).natDegree := Polynomial.natDegree_pow_le
      _ ≤ M := by omega
  have hdeg_P0_le : P0.natDegree ≤ M := by
    dsimp only [P0]
    have h1 : (A1 * B2 - A2 * B1).natDegree ≤ d1 + d2 :=
      le_trans (Polynomial.natDegree_sub_le _ _) (max_le hdeg_A1B2 hdeg_A2B1)
    calc ((A1 * B2 - A2 * B1) ^ 2).natDegree
        ≤ 2 * (A1 * B2 - A2 * B1).natDegree := Polynomial.natDegree_pow_le
      _ ≤ M := by omega
  have hdeg_S0_le : S0.natDegree ≤ M := by
    dsimp only [S0]
    have h1 : (A1 * B2 + A2 * B1).natDegree ≤ d1 + d2 :=
      le_trans (Polynomial.natDegree_add_le _ _) (max_le hdeg_A1B2 hdeg_A2B1)
    have h2 : (B1 * B2 + C uK7 * A1 * A2).natDegree ≤ d1 + d2 :=
      le_trans (Polynomial.natDegree_add_le _ _) (max_le hdeg_B1B2 hdeg_uA1A2)
    have h3 : ((A1 * B2 + A2 * B1) * (B1 * B2 + C uK7 * A1 * A2)).natDegree ≤ M :=
      le_trans Polynomial.natDegree_mul_le (by omega)
    have h4 : (2 * (1 + C uK7) * A1 * A2 * B1 * B2).natDegree ≤ M := by
      have h4a : (2 * (1 + C uK7) : Polynomial K7) = C (2 * (1 + uK7)) := by
        simp [map_mul, map_add, map_one, map_ofNat]
      have h4b : 2 * (1 + C uK7) * A1 * A2 * B1 * B2 =
          C (2 * (1 + uK7)) * ((A1 * A2) * (B1 * B2)) := by rw [h4a]; ring
      rw [h4b]
      exact le_trans (Polynomial.natDegree_C_mul_le _ _)
        (le_trans Polynomial.natDegree_mul_le (by omega))
    have hS_rewrite : 2 * ((A1 * B2 + A2 * B1) * (B1 * B2 + C uK7 * A1 * A2) -
        2 * (1 + C uK7) * A1 * A2 * B1 * B2) =
        C (2 : K7) * ((A1 * B2 + A2 * B1) * (B1 * B2 + C uK7 * A1 * A2) -
          2 * (1 + C uK7) * A1 * A2 * B1 * B2) := by
      rw [map_ofNat]
    rw [hS_rewrite]
    exact le_trans (Polynomial.natDegree_C_mul_le _ _)
      (le_trans (Polynomial.natDegree_sub_le _ _) (max_le h3 h4))
  apply le_antisymm
  · exact max_le (max_le hdeg_D0_le hdeg_S0_le) hdeg_P0_le
  · -- Show NOT ALL THREE coefficients of X^M vanish!
    by_contra hlt
    push Not at hlt
    have hDM : D0.coeff M = 0 :=
      Polynomial.coeff_eq_zero_of_natDegree_lt
        (lt_of_le_of_lt (le_trans (le_max_left _ _) (le_max_left _ _)) hlt)
    have hSM : S0.coeff M = 0 :=
      Polynomial.coeff_eq_zero_of_natDegree_lt
        (lt_of_le_of_lt (le_trans (le_max_right _ _) (le_max_left _ _)) hlt)
    have hPM : P0.coeff M = 0 :=
      Polynomial.coeff_eq_zero_of_natDegree_lt (lt_of_le_of_lt (le_max_right _ _) hlt)
    set a1 := A1.coeff d1
    set b1 := B1.coeff d1
    set a2 := A2.coeff d2
    set b2 := B2.coeff d2
    have h1_nz : a1 ≠ 0 ∨ b1 ≠ 0 := by
      by_cases h : A1.natDegree ≤ B1.natDegree
      · right; dsimp only [b1]; rw [show d1 = B1.natDegree from max_eq_right h]; exact Polynomial.leadingCoeff_ne_zero.mpr hB1
      · push Not at h
        left
        have hA1_ne : A1 ≠ 0 := by intro h0; rw [h0] at h; simp at h
        dsimp only [a1]; rw [show d1 = A1.natDegree from max_eq_left (le_of_lt h)]
        exact Polynomial.leadingCoeff_ne_zero.mpr hA1_ne
    have h2_nz : a2 ≠ 0 ∨ b2 ≠ 0 := by
      by_cases h : A2.natDegree ≤ B2.natDegree
      · right; dsimp only [b2]; rw [show d2 = B2.natDegree from max_eq_right h]; exact Polynomial.leadingCoeff_ne_zero.mpr hB2
      · push Not at h
        left
        have hA2_ne : A2 ≠ 0 := by intro h0; rw [h0] at h; simp at h
        dsimp only [a2]; rw [show d2 = A2.natDegree from max_eq_left (le_of_lt h)]
        exact Polynomial.leadingCoeff_ne_zero.mpr hA2_ne
    have hM_split : M = (d1 + d2) + (d1 + d2) := by omega
    have hD_c : D0.coeff M = (b1 * b2 - uK7 * a1 * a2) ^ 2 := by
      dsimp only [D0]
      rw [sq, hM_split, hcoeff_mul _ _ (d1 + d2) (d1 + d2)
        (le_trans (Polynomial.natDegree_sub_le _ _) (max_le hdeg_B1B2 hdeg_uA1A2))
        (le_trans (Polynomial.natDegree_sub_le _ _) (max_le hdeg_B1B2 hdeg_uA1A2))]
      rw [Polynomial.coeff_sub, hcoeff_mul B1 B2 d1 d2 hB1_le hB2_le, mul_assoc,
        Polynomial.coeff_C_mul, hcoeff_mul A1 A2 d1 d2 hA1_le hA2_le]
      ring
    have hP_c : P0.coeff M = (a1 * b2 - a2 * b1) ^ 2 := by
      dsimp only [P0]
      rw [sq, hM_split, hcoeff_mul _ _ (d1 + d2) (d1 + d2)
        (le_trans (Polynomial.natDegree_sub_le _ _) (max_le hdeg_A1B2 hdeg_A2B1))
        (le_trans (Polynomial.natDegree_sub_le _ _) (max_le hdeg_A1B2 hdeg_A2B1))]
      rw [Polynomial.coeff_sub, hcoeff_mul A1 B2 d1 d2 hA1_le hB2_le,
        add_comm d1 d2, hcoeff_mul A2 B1 d2 d1 hA2_le hB1_le]
      ring
    have hS_c : S0.coeff M = 2 * ((a1 * b2 + a2 * b1) * (b1 * b2 + uK7 * a1 * a2) -
        2 * (1 + uK7) * a1 * a2 * b1 * b2) := by
      dsimp only [S0]
      have h4a : 2 * (1 + C uK7) * A1 * A2 * B1 * B2 =
          C (2 * (1 + uK7)) * ((A1 * A2) * (B1 * B2)) := by
        simp [map_mul, map_add, map_one, map_ofNat]; ring
      rw [h4a]
      have hS_rw : 2 * ((A1 * B2 + A2 * B1) * (B1 * B2 + C uK7 * A1 * A2) -
          C (2 * (1 + uK7)) * (A1 * A2 * (B1 * B2))) =
          C (2 : K7) * ((A1 * B2 + A2 * B1) * (B1 * B2 + C uK7 * A1 * A2) -
            C (2 * (1 + uK7)) * (A1 * A2 * (B1 * B2))) := by
        rw [map_ofNat]
      rw [hS_rw, Polynomial.coeff_C_mul, Polynomial.coeff_sub, Polynomial.coeff_C_mul,
        hM_split,
        hcoeff_mul _ _ (d1 + d2) (d1 + d2)
          (le_trans (Polynomial.natDegree_add_le _ _) (max_le hdeg_A1B2 hdeg_A2B1))
          (le_trans (Polynomial.natDegree_add_le _ _) (max_le hdeg_B1B2 hdeg_uA1A2)),
        hcoeff_mul (A1 * A2) (B1 * B2) (d1 + d2) (d1 + d2) hdeg_A1A2 hdeg_B1B2]
      rw [Polynomial.coeff_add, Polynomial.coeff_add, hcoeff_mul A1 B2 d1 d2 hA1_le hB2_le,
        show d1 + d2 = d2 + d1 from add_comm d1 d2, hcoeff_mul A2 B1 d2 d1 hA2_le hB1_le,
        show d2 + d1 = d1 + d2 from add_comm d2 d1, hcoeff_mul B1 B2 d1 d2 hB1_le hB2_le,
        mul_assoc (C uK7), Polynomial.coeff_C_mul, hcoeff_mul A1 A2 d1 d2 hA1_le hA2_le]
      ring
    have ht1 : b1 * b2 = uK7 * a1 * a2 := sub_eq_zero.mp (sq_eq_zero_iff.mp (hD_c ▸ hDM))
    have ht2 : a1 * b2 = a2 * b1 := sub_eq_zero.mp (sq_eq_zero_iff.mp (hP_c ▸ hPM))
    have htS : (a1 * b2 + a2 * b1) * (b1 * b2 + uK7 * a1 * a2) =
        2 * (1 + uK7) * a1 * a2 * b1 * b2 := by
      have h0 : 2 * ((a1 * b2 + a2 * b1) * (b1 * b2 + uK7 * a1 * a2) -
          2 * (1 + uK7) * a1 * a2 * b1 * b2) = 0 := hS_c ▸ hSM
      exact sub_eq_zero.mp ((mul_eq_zero.mp h0).resolve_left two_ne_zero_K7)
    have hb1_ne : b1 ≠ 0 := by
      intro hb1
      have ha1 : a1 ≠ 0 := h1_nz.resolve_right (not_not.mpr hb1)
      rw [hb1, zero_mul] at ht1; rw [hb1, mul_zero] at ht2
      have ha2 : a2 = 0 := (mul_eq_zero.mp ht1.symm).resolve_left (mul_ne_zero uK7_ne_zero ha1)
      have hb2 : b2 = 0 := (mul_eq_zero.mp ht2).resolve_left ha1
      exact h2_nz.elim (fun h => h ha2) (fun h => h hb2)
    have hb2_ne : b2 ≠ 0 := by
      intro hb2
      have ha2 : a2 ≠ 0 := h2_nz.resolve_right (not_not.mpr hb2)
      rw [hb2, mul_zero] at ht1 ht2
      have ha1 : a1 = 0 := (mul_eq_zero.mp ((mul_eq_zero.mp ht1.symm).resolve_right ha2)).resolve_left uK7_ne_zero
      have hb1 : b1 = 0 := (mul_eq_zero.mp ht2.symm).resolve_left ha2
      exact h1_nz.elim (fun h => h ha1) (fun h => h hb1)
    have ha1_ne : a1 ≠ 0 := by
      intro ha1; rw [ha1, mul_zero, zero_mul] at ht1; exact mul_ne_zero hb1_ne hb2_ne ht1
    have ha2_ne : a2 ≠ 0 := by
      intro ha2; rw [ha2, mul_zero] at ht1; exact mul_ne_zero hb1_ne hb2_ne ht1
    have hb2_sq : b2 ^ 2 = uK7 * a2 ^ 2 := by
      have h : a1 * (b2 ^ 2 - uK7 * a2 ^ 2) = 0 := by linear_combination a2 * ht1 + b2 * ht2
      exact sub_eq_zero.mp ((mul_eq_zero.mp h).resolve_left ha1_ne)
    have hlin : 2 * b2 = (1 + uK7) * a2 := by
      have h : (2 * a1 * b1 * b2) * (2 * b2 - (1 + uK7) * a2) = 0 := by
        linear_combination htS + (a1 * b2 + a2 * b1) * ht1 + 2 * b1 * b2 * ht2
      have hne : 2 * a1 * b1 * b2 ≠ 0 :=
        mul_ne_zero (mul_ne_zero (mul_ne_zero two_ne_zero_K7 ha1_ne) hb1_ne) hb2_ne
      exact sub_eq_zero.mp ((mul_eq_zero.mp h).resolve_left hne)
    have hcontra : (1 - uK7) ^ 2 * a2 ^ 2 = 0 := by
      linear_combination 4 * hb2_sq - (2 * b2 + (1 + uK7) * a2) * hlin
    exact uK7_ne_one (sub_eq_zero.mp (sq_eq_zero_iff.mp
      ((mul_eq_zero.mp hcontra).resolve_right (pow_ne_zero 2 ha2_ne)))).symm

/-- Exact height parallelogram law for $H(a, b) := \mathrm{rfHeight}(S(\mathrm{pt}(a, b)))$! -/
lemma rfHeight_pt_parallelogram (a1 b1 a2 b2 : ℤ) :
    rfHeight (pt (a1 + a2) (b1 + b2)).sqRat + rfHeight (pt (a1 - a2) (b1 - b2)).sqRat =
      2 * rfHeight (pt a1 b1).sqRat + 2 * rfHeight (pt a2 b2).sqRat := by
  rw [pt_add_sqRat, pt_sub_sqRat]
  set P := pt a1 b1
  set Q := pt a2 b2
  set A1 := P.sqRat.num
  set B1 := P.sqRat.denom
  set A2 := Q.sqRat.num
  set B2 := Q.sqRat.denom
  have hB1 : B1 ≠ 0 := P.sqRat.denom_ne_zero
  have hB2 : B2 ≠ 0 := Q.sqRat.denom_ne_zero
  have hc1 : IsCoprime A1 B1 := P.sqRat.isCoprime_num_denom
  have hc2 : IsCoprime A2 B2 := Q.sqRat.isCoprime_num_denom
  have hB1_0 : B1.eval 0 ≠ 0 := (MatchesPS_num_denom P.sqRat_matches).1
  have hB2_0 : B2.eval 0 ≠ 0 := (MatchesPS_num_denom Q.sqRat_matches).1
  have hA1_0 : A1.eval 0 = 0 := by
    have hps := (MatchesPS_num_denom P.sqRat_matches).2
    have hcc := congrArg PowerSeries.constantCoeff hps
    have hccN : PowerSeries.constantCoeff (A1 : PowerSeries K7) = A1.eval 0 := by
      rw [← PowerSeries.coeff_zero_eq_constantCoeff, Polynomial.coeff_coe, Polynomial.coeff_zero_eq_eval_zero]
    rw [map_mul, map_pow, P.hX0, zero_pow (show 2 ≠ 0 by decide), mul_zero, hccN] at hcc
    exact hcc.symm
  have hA2_0 : A2.eval 0 = 0 := by
    have hps := (MatchesPS_num_denom Q.sqRat_matches).2
    have hcc := congrArg PowerSeries.constantCoeff hps
    have hccN : PowerSeries.constantCoeff (A2 : PowerSeries K7) = A2.eval 0 := by
      rw [← PowerSeries.coeff_zero_eq_constantCoeff, Polynomial.coeff_coe, Polynomial.coeff_zero_eq_eval_zero]
    rw [map_mul, map_pow, Q.hX0, zero_pow (show 2 ≠ 0 by decide), mul_zero, hccN] at hcc
    exact hcc.symm
  set D0 := (B1 * B2 - C uK7 * A1 * A2) ^ 2
  set S0 := 2 * ((A1 * B2 + A2 * B1) * (B1 * B2 + C uK7 * A1 * A2) -
    2 * (1 + C uK7) * A1 * A2 * B1 * B2)
  set P0 := (A1 * B2 - A2 * B1) ^ 2
  have hD0_ne : D0 ≠ 0 := by
    intro h0
    have hev := congrArg (Polynomial.eval 0) h0
    simp only [D0, eval_pow, eval_sub, eval_mul, eval_C, hA1_0, hA2_0, mul_zero, sub_zero,
      eval_zero] at hev
    exact pow_ne_zero 2 (mul_ne_zero hB1_0 hB2_0) hev
  obtain ⟨hsum, hmul⟩ := jacobi_sum_mul_sqRat P Q
  have haB1 : algebraMap (Polynomial K7) (RatFunc K7) B1 ≠ 0 := poly_alg_ne_zero_of_eval_zero hB1_0
  have haB2 : algebraMap (Polynomial K7) (RatFunc K7) B2 ≠ 0 := poly_alg_ne_zero_of_eval_zero hB2_0
  have haD0 : algebraMap (Polynomial K7) (RatFunc K7) D0 ≠ 0 := by
    intro h0; exact hD0_ne (RatFunc.algebraMap_injective K7 (h0.trans (map_zero _).symm))
  have hsP_eq : P.sqRat = algebraMap (Polynomial K7) (RatFunc K7) A1 /
      algebraMap (Polynomial K7) (RatFunc K7) B1 := (RatFunc.num_div_denom P.sqRat).symm
  have hsQ_eq : Q.sqRat = algebraMap (Polynomial K7) (RatFunc K7) A2 /
      algebraMap (Polynomial K7) (RatFunc K7) B2 := (RatFunc.num_div_denom Q.sqRat).symm
  have hsum' : (addPt P Q).sqRat + (addPt P (negPt Q)).sqRat =
      algebraMap (Polynomial K7) (RatFunc K7) S0 / algebraMap (Polynomial K7) (RatFunc K7) D0 := by
    rw [hsum, hsP_eq, hsQ_eq]
    simp only [S0, D0, map_mul, map_sub, map_add, map_pow, map_one, map_ofNat]
    have hden_ne : (algebraMap (Polynomial K7) (RatFunc K7) B1 *
        algebraMap (Polynomial K7) (RatFunc K7) B2 -
        algebraMap (Polynomial K7) (RatFunc K7) (C uK7) *
          algebraMap (Polynomial K7) (RatFunc K7) A1 *
          algebraMap (Polynomial K7) (RatFunc K7) A2) ^ 2 ≠ 0 := by
      simpa only [D0, map_pow, map_sub, map_mul] using haD0
    field_simp [haB1, haB2, hden_ne]
  have hmul' : (addPt P Q).sqRat * (addPt P (negPt Q)).sqRat =
      algebraMap (Polynomial K7) (RatFunc K7) P0 / algebraMap (Polynomial K7) (RatFunc K7) D0 := by
    rw [hmul, hsP_eq, hsQ_eq]
    simp only [P0, D0, map_mul, map_sub, map_pow]
    have hden_ne : (algebraMap (Polynomial K7) (RatFunc K7) B1 *
        algebraMap (Polynomial K7) (RatFunc K7) B2 -
        algebraMap (Polynomial K7) (RatFunc K7) (C uK7) *
          algebraMap (Polynomial K7) (RatFunc K7) A1 *
          algebraMap (Polynomial K7) (RatFunc K7) A2) ^ 2 ≠ 0 := by
      simpa only [D0, map_pow, map_sub, map_mul] using haD0
    field_simp [haB1, haB2, hden_ne]
  rw [rfHeight_add_rfHeight_of_sum_mul _ _ D0 S0 P0 hD0_ne hsum' hmul'
    (jacobi_triple_coprime A1 B1 A2 B2 hc1 hc2),
    jacobi_triple_deg A1 B1 A2 B2 hB1 hB2]
  rfl

/-- Helper: compute `rfHeight` of a coprime fraction `N / D`. -/
lemma rfHeight_div_of_isCoprime {N D : Polynomial K7} (hD : D ≠ 0) (hcop : IsCoprime N D) :
    rfHeight (algebraMap (Polynomial K7) (RatFunc K7) N /
      algebraMap (Polynomial K7) (RatFunc K7) D) = max N.natDegree D.natDegree := by
  set r := algebraMap (Polynomial K7) (RatFunc K7) N / algebraMap (Polynomial K7) (RatFunc K7) D
  have hsum : r + 0 = algebraMap (Polynomial K7) (RatFunc K7) N /
      algebraMap (Polynomial K7) (RatFunc K7) D := by simp [r]
  have hmul : r * 0 = algebraMap (Polynomial K7) (RatFunc K7) 0 /
      algebraMap (Polynomial K7) (RatFunc K7) D := by simp
  have h0 : rfHeight (0 : RatFunc K7) = 0 := by simp [rfHeight]
  have hcop3 : ∀ q : Polynomial K7, Irreducible q → q ∣ D → q ∣ N → q ∣ 0 → False := by
    intro q hq hqD hqN _; exact hq.not_isUnit (hcop.isUnit_of_dvd' hqN hqD)
  have h := rfHeight_add_rfHeight_of_sum_mul r 0 D N 0 hD hsum hmul hcop3
  simp only [h0, add_zero, Polynomial.natDegree_zero] at h
  omega

lemma rfHeight_pt_zero_zero : rfHeight (pt 0 0).sqRat = 0 := by
  have h : (pt 0 0).sqRat = 0 := by
    have h0 := pt_sqRat_eq_of_Lu_eq (P := pt 0 0) (Q := zeroPt) (by
      rw [subst_Lu_pt, subst_Lu_zeroPt]; simp)
    rw [h0]; simp [Pt.sqRat, zeroPt]
  rw [h]; simp [rfHeight]

lemma rfHeight_pt_one_zero : rfHeight (pt 1 0).sqRat = 2 := by
  have h : (pt 1 0).sqRat = algebraMap (Polynomial K7) (RatFunc K7) (X ^ 2) /
      algebraMap (Polynomial K7) (RatFunc K7) 1 := by
    have h1 := pt_sqRat_eq_of_Lu_eq (P := pt 1 0) (Q := onePt) (by
      rw [subst_Lu_pt, subst_Lu_onePt]; simp)
    rw [h1]
    simp [Pt.sqRat, onePt, sq]
  rw [h, rfHeight_div_of_isCoprime one_ne_zero isCoprime_one_right]
  simp

private lemma isCoprime_of_isUnit_left' {R : Type*} [CommRing R] {u v : R} (hu : IsUnit u) :
    IsCoprime u v :=
  ⟨(hu.unit⁻¹ : Rˣ), 0, by simp⟩

lemma rfHeight_pt_zero_one : rfHeight (pt 0 1).sqRat = 4 := by
  set N : Polynomial K7 := C (piK7 ^ 2) * X ^ 2
  set D : Polynomial K7 := (1 + C suK7 * X ^ 2) ^ 2
  have h : (pt 0 1).sqRat = algebraMap (Polynomial K7) (RatFunc K7) N /
      algebraMap (Polynomial K7) (RatFunc K7) D := by
    have h1 := pt_sqRat_eq_of_Lu_eq (P := pt 0 1) (Q := phiPt) (by
      rw [subst_Lu_pt, subst_Lu_phiPt]; simp)
    rw [h1]
    have hD1_ne : algebraMap (Polynomial K7) (RatFunc K7) (1 + C suK7 * X ^ 2) ≠ 0 :=
      poly_alg_ne_zero_of_eval_zero (by simp)
    simp only [Pt.sqRat, phiPt, sq, QuadF.mul_c0, QuadF.ofRat_c0, QuadF.ofRat_c1, mul_zero,
      add_zero, N, D, map_mul, map_neg, map_add, map_one]
    field_simp [hD1_ne]
  have hD_ne : D ≠ 0 := by
    intro h0; have := congrArg (Polynomial.eval 0) h0; simp [D] at this
  have hcop : IsCoprime N D := by
    have hcop_base : IsCoprime (X ^ 2 : Polynomial K7) (1 + C suK7 * X ^ 2) :=
      ⟨-C suK7, 1, by ring⟩
    have hcop_sq : IsCoprime (X ^ 2 : Polynomial K7) D := hcop_base.pow_right
    have hC_unit : IsUnit (C (piK7 ^ 2) : Polynomial K7) :=
      Polynomial.isUnit_C.mpr (isUnit_iff_ne_zero.mpr (pow_ne_zero 2 piK7_ne_zero))
    exact (isCoprime_of_isUnit_left' hC_unit).mul_left hcop_sq
  rw [h, rfHeight_div_of_isCoprime hD_ne hcop]
  have hdegN : N.natDegree = 2 := by
    simp only [N]
    rw [Polynomial.natDegree_C_mul (pow_ne_zero 2 piK7_ne_zero), Polynomial.natDegree_X_pow]
  have hdegD : D.natDegree = 4 := by
    simp only [D]
    have hlin : (1 + C suK7 * X ^ 2).natDegree = 2 := by
      rw [add_comm, Polynomial.natDegree_add_eq_left_of_natDegree_lt]
      · rw [Polynomial.natDegree_C_mul suK7_ne_zero, Polynomial.natDegree_X_pow]
      · rw [Polynomial.natDegree_C_mul suK7_ne_zero, Polynomial.natDegree_X_pow,
          Polynomial.natDegree_one]; omega
    rw [Polynomial.natDegree_pow, hlin]
  rw [hdegN, hdegD]; norm_num

lemma rfHeight_pt_one_one : rfHeight (pt 1 1).sqRat = 4 := by
  set c : K7 := (1 - piK7) ^ 2
  have hc_ne : c ≠ 0 := by
    apply pow_ne_zero 2
    intro h0; have := congrArg QuadNeg7.im h0; simp [piK7] at this
  set N : Polynomial K7 := C c * X ^ 2 * (1 - C uK7 * X ^ 2)
  set D : Polynomial K7 := 1 - X ^ 2
  have h : (pt 1 1).sqRat = algebraMap (Polynomial K7) (RatFunc K7) N /
      algebraMap (Polynomial K7) (RatFunc K7) D := by
    have h1 : (pt 1 1).sqRat = (addPt onePt phiPt).sqRat := by
      apply pt_sqRat_eq_of_Lu_eq
      rw [subst_Lu_pt, subst_Lu_addPt, subst_Lu_onePt, subst_Lu_phiPt]
      simp only [Int.cast_one, one_mul, map_sub, map_one, map_neg]; ring
    rw [h1]
    have hcoeff1 : -suK7 * (1 + piK7) = (1 - piK7) * (1 + 2 * suK7) := by
      ext <;> simp [suK7, piK7] <;> norm_num
    have hcoeff2 : uK7 - uK7 * piK7 ^ 2 = -(1 + 2 * suK7) := by
      ext <;> simp [sq, uK7, piK7, suK7] <;> norm_num
    set aX : RatFunc K7 := algebraMap (Polynomial K7) (RatFunc K7) X
    set aS : RatFunc K7 := algebraMap (Polynomial K7) (RatFunc K7) (C suK7)
    set aU : RatFunc K7 := algebraMap (Polynomial K7) (RatFunc K7) (C uK7)
    set aP : RatFunc K7 := algebraMap (Polynomial K7) (RatFunc K7) (C piK7)
    have hDen1_ne : 1 + aS * aX ^ 2 ≠ 0 := by
      have : 1 + aS * aX ^ 2 = algebraMap (Polynomial K7) (RatFunc K7) (1 + C suK7 * X ^ 2) := by
        simp [aS, aX]
      rw [this]; exact poly_alg_ne_zero_of_eval_zero (by simp)
    have hDen2_ne : 1 - aX ^ 2 ≠ 0 := by
      have : 1 - aX ^ 2 = algebraMap (Polynomial K7) (RatFunc K7) (1 - X ^ 2) := by simp [aX]
      rw [this]; exact poly_alg_ne_zero_of_eval_zero (by simp)
    have hDen3_ne : 1 + (1 + 2 * aS) * aX ^ 2 ≠ 0 := by
      have : 1 + (1 + 2 * aS) * aX ^ 2 =
          algebraMap (Polynomial K7) (RatFunc K7) (1 + C (1 + 2 * suK7) * X ^ 2) := by
        simp [aS, aX, map_add, map_mul, map_ofNat]
      rw [this]; exact poly_alg_ne_zero_of_eval_zero (by simp)
    have hF_eq : F_rat = (1 - aX ^ 2) * (1 - aU * aX ^ 2) := by
      simp [F_rat, F_poly, aX, aU]
    have hsu2 : aS ^ 2 = aU := by
      simp only [aS, aU, ← map_pow, suK7_sq]
    have hRel1 : -aS * (1 + aP) = (1 - aP) * (1 + 2 * aS) := by
      have := congrArg (fun z => algebraMap (Polynomial K7) (RatFunc K7) (C z)) hcoeff1
      simpa only [aS, aP, map_neg, map_mul, map_add, map_sub, map_one, map_ofNat] using this
    have hRel2 : aU - aU * aP ^ 2 = -(1 + 2 * aS) := by
      have := congrArg (fun z => algebraMap (Polynomial K7) (RatFunc K7) (C z)) hcoeff2
      simpa only [aU, aP, aS, map_sub, map_mul, map_pow, map_neg, map_add, map_one, map_ofNat] using this
    have hNum : (aX * ((1 - aS * aX ^ 2) / (1 + aS * aX ^ 2) ^ 2) +
        (-aP * aX / (1 + aS * aX ^ 2))) * (1 + aS * aX ^ 2) ^ 2 =
        aX * (1 - aP) * (1 + (1 + 2 * aS) * aX ^ 2) := by
      have h1' : aX * ((1 - aS * aX ^ 2) / (1 + aS * aX ^ 2) ^ 2) * (1 + aS * aX ^ 2) ^ 2 =
          aX * (1 - aS * aX ^ 2) := by
        rw [mul_assoc, div_mul_cancel₀ _ (pow_ne_zero 2 hDen1_ne)]
      have h2' : (-aP * aX / (1 + aS * aX ^ 2)) * (1 + aS * aX ^ 2) ^ 2 =
          (-aP * aX) * (1 + aS * aX ^ 2) := by
        rw [sq (1 + aS * aX ^ 2), ← mul_assoc, div_mul_cancel₀ _ hDen1_ne]
      rw [add_mul, h1', h2']
      linear_combination aX ^ 3 * hRel1
    have hDen : (1 - aU * aX ^ 2 * (-aP * aX / (1 + aS * aX ^ 2)) ^ 2) * (1 + aS * aX ^ 2) ^ 2 =
        (1 - aX ^ 2) * (1 + (1 + 2 * aS) * aX ^ 2) := by
      have h1' : aU * aX ^ 2 * (-aP * aX / (1 + aS * aX ^ 2)) ^ 2 * (1 + aS * aX ^ 2) ^ 2 =
          aU * aX ^ 2 * (-aP * aX) ^ 2 := by
        rw [div_pow, mul_assoc, div_mul_cancel₀ _ (pow_ne_zero 2 hDen1_ne)]
      rw [sub_mul, one_mul, h1']
      linear_combination aX ^ 4 * (hsu2 + hRel2)
    have hqD_c1 : (1 - uQuadF * onePt.qX ^ 2 * phiPt.qX ^ 2).c1 = 0 := by
      simp only [QuadF.sub_c1, QuadF.one_c1, QuadF.mul_c1, uQuadF, QuadF.ofRat_c1,
        onePt.qX_sq_c1, phiPt.qX_sq_c1]
      ring
    have hphi_qX_c0 : phiPt.qX.c0 = -aP * aX / (1 + aS * aX ^ 2) := by
      simp only [phiPt, QuadF.ofRat_c0, map_mul, map_neg, map_add, map_one, map_pow, aP, aX, aS]
    have hphi_qY_c1 : phiPt.qY.c1 = (1 - aS * aX ^ 2) / (1 + aS * aX ^ 2) ^ 2 := by
      simp only [phiPt, QuadF.mul_c1, QuadF.ofRat_c0, QuadF.ofRat_c1, QuadF.y_c0, QuadF.y_c1,
        mul_one, zero_mul, add_zero, map_sub, map_add, map_mul, map_one, map_pow, aS, aX]
    have hqD_c0 : (1 - uQuadF * onePt.qX ^ 2 * phiPt.qX ^ 2).c0 =
        1 - aU * aX ^ 2 * (-aP * aX / (1 + aS * aX ^ 2)) ^ 2 := by
      simp only [QuadF.sub_c0, QuadF.one_c0, QuadF.mul_c0, QuadF.mul_c1, uQuadF, QuadF.ofRat_c0,
        QuadF.ofRat_c1, onePt.qX_sq_c1, phiPt.qX_sq_c1, mul_zero, zero_mul, add_zero]
      have h1s : (onePt.qX ^ 2).c0 = aX ^ 2 := by simp [onePt, sq, aX]
      have h2s : (phiPt.qX ^ 2).c0 = (-aP * aX / (1 + aS * aX ^ 2)) ^ 2 := by
        rw [sq, QuadF.mul_c0, hphi_qX_c0, show phiPt.qX.c1 = 0 from rfl]; ring
      rw [h1s, h2s]
    have hqD_eq : 1 - uQuadF * onePt.qX ^ 2 * phiPt.qX ^ 2 =
        QuadF.ofRat (1 - aU * aX ^ 2 * (-aP * aX / (1 + aS * aX ^ 2)) ^ 2) := by
      ext
      · exact hqD_c0
      · exact hqD_c1
    have hqX_c1 : (addPt onePt phiPt).qX.c1 =
        (aX * ((1 - aS * aX ^ 2) / (1 + aS * aX ^ 2) ^ 2) +
          (-aP * aX / (1 + aS * aX ^ 2))) /
        (1 - aU * aX ^ 2 * (-aP * aX / (1 + aS * aX ^ 2)) ^ 2) := by
      change ((onePt.qX * phiPt.qY + phiPt.qX * onePt.qY) /
        (1 - uQuadF * onePt.qX ^ 2 * phiPt.qX ^ 2)).c1 = _
      rw [div_eq_mul_inv, hqD_eq, QuadF.inv_ofRat]
      have hphi_qX_c1 : phiPt.qX.c1 = 0 := rfl
      have hphi_qY_c0 : phiPt.qY.c0 = 0 := by
        simp only [phiPt, QuadF.mul_c0, QuadF.ofRat_c1, QuadF.y_c0, mul_zero, zero_mul, add_zero]
      simp only [QuadF.mul_c1, QuadF.add_c1, QuadF.add_c0, QuadF.ofRat_c0, QuadF.ofRat_c1,
        hphi_qX_c0, hphi_qX_c1, hphi_qY_c0, hphi_qY_c1,
        show onePt.qX.c0 = aX from rfl, show onePt.qX.c1 = 0 from rfl,
        show onePt.qY.c0 = 0 from rfl, show onePt.qY.c1 = 1 from rfl, div_eq_mul_inv]
      ring
    have hqX_c0 : (addPt onePt phiPt).qX.c0 = 0 := by
      have hp := (addPt onePt phiPt).hpar
      have hpar : (addPt onePt phiPt).par = true := rfl
      rw [hpar] at hp
      exact hp.1
    have hqX_c1_simp : (addPt onePt phiPt).qX.c1 = aX * (1 - aP) / (1 - aX ^ 2) := by
      rw [hqX_c1]
      have hDen_ne0 : 1 - aU * aX ^ 2 * (-aP * aX / (1 + aS * aX ^ 2)) ^ 2 ≠ 0 := by
        intro h0
        have := congrArg (· * (1 + aS * aX ^ 2) ^ 2) h0
        rw [zero_mul, hDen] at this
        exact mul_ne_zero hDen2_ne hDen3_ne this
      rw [div_eq_div_iff hDen_ne0 hDen2_ne]
      apply mul_right_cancel₀ (pow_ne_zero 2 hDen1_ne)
      calc (aX * ((1 - aS * aX ^ 2) / (1 + aS * aX ^ 2) ^ 2) + -aP * aX / (1 + aS * aX ^ 2)) *
            (1 - aX ^ 2) * (1 + aS * aX ^ 2) ^ 2
          = ((aX * ((1 - aS * aX ^ 2) / (1 + aS * aX ^ 2) ^ 2) + -aP * aX / (1 + aS * aX ^ 2)) *
              (1 + aS * aX ^ 2) ^ 2) * (1 - aX ^ 2) := by ring
        _ = (aX * (1 - aP) * (1 + (1 + 2 * aS) * aX ^ 2)) * (1 - aX ^ 2) := by rw [hNum]
        _ = aX * (1 - aP) * ((1 - aX ^ 2) * (1 + (1 + 2 * aS) * aX ^ 2)) := by ring
        _ = aX * (1 - aP) *
              ((1 - aU * aX ^ 2 * (-aP * aX / (1 + aS * aX ^ 2)) ^ 2) * (1 + aS * aX ^ 2) ^ 2) := by
              rw [← hDen]
        _ = aX * (1 - aP) * (1 - aU * aX ^ 2 * (-aP * aX / (1 + aS * aX ^ 2)) ^ 2) *
              (1 + aS * aX ^ 2) ^ 2 := by ring
    simp only [Pt.sqRat, sq, QuadF.mul_c0, hqX_c0, hqX_c1_simp, hF_eq, N, D, c, map_mul,
      map_sub, map_one, aX, aU, aP]
    field_simp [hDen2_ne]
    ring
  have hD_ne : D ≠ 0 := by
    intro h0; have := congrArg (Polynomial.eval 0) h0; simp [D] at this
  have hcop : IsCoprime N D := by
    have hC_unit : IsUnit (C c : Polynomial K7) :=
      Polynomial.isUnit_C.mpr (isUnit_iff_ne_zero.mpr hc_ne)
    have hcX2 : IsCoprime (X ^ 2 : Polynomial K7) D := ⟨1, 1, by simp [D]⟩
    have h1u : 1 - uK7 ≠ 0 := sub_ne_zero.mpr uK7_ne_one.symm
    have hc1u : IsCoprime (1 - C uK7 * X ^ 2) D :=
      ⟨C (1 - uK7)⁻¹, C (-uK7 * (1 - uK7)⁻¹), by
        simp only [D]
        have hsum : C (1 - uK7)⁻¹ * (1 - C uK7 * X ^ 2) +
            C (-uK7 * (1 - uK7)⁻¹) * (1 - X ^ 2) =
            C ((1 - uK7)⁻¹ * (1 - uK7)) := by
          simp only [map_mul, map_neg, map_sub, map_one]; ring
        rw [hsum, inv_mul_cancel₀ h1u, map_one]⟩
    exact ((isCoprime_of_isUnit_left' hC_unit).mul_left hcX2).mul_left hc1u
  rw [h, rfHeight_div_of_isCoprime hD_ne hcop]
  have hdegN : N.natDegree = 4 := by
    simp only [N]
    have h1u_deg : (1 - C uK7 * X ^ 2).natDegree = 2 := by
      have : (1 - C uK7 * X ^ 2 : Polynomial K7) = C (-uK7) * X ^ 2 + 1 := by
        simp only [map_neg]; ring
      rw [this, Polynomial.natDegree_add_eq_left_of_natDegree_lt]
      · rw [Polynomial.natDegree_C_mul (neg_ne_zero.mpr uK7_ne_zero), Polynomial.natDegree_X_pow]
      · rw [Polynomial.natDegree_C_mul (neg_ne_zero.mpr uK7_ne_zero), Polynomial.natDegree_X_pow,
          Polynomial.natDegree_one]; omega
    have hCX2_ne : C c * X ^ 2 ≠ 0 := mul_ne_zero (Polynomial.C_ne_zero.mpr hc_ne) (pow_ne_zero 2 X_ne_zero)
    have h1u_ne : 1 - C uK7 * X ^ 2 ≠ 0 := by
      intro h0; have := congrArg (Polynomial.eval 0) h0; simp at this
    rw [Polynomial.natDegree_mul hCX2_ne h1u_ne, Polynomial.natDegree_C_mul hc_ne,
      Polynomial.natDegree_X_pow, h1u_deg]
  have hdegD : D.natDegree = 2 := by
    have : D = C (-1 : K7) * X ^ 2 + 1 := by simp only [D, map_neg, map_one]; ring
    rw [this, Polynomial.natDegree_add_eq_left_of_natDegree_lt]
    · rw [Polynomial.natDegree_C_mul (by simp), Polynomial.natDegree_X_pow]
    · rw [Polynomial.natDegree_C_mul (by simp), Polynomial.natDegree_X_pow,
        Polynomial.natDegree_one]; omega
  rw [hdegN, hdegD]; norm_num

/-- **Exact quadratic height formula**: for ALL $(a, b) \in \mathbb{Z}^2$,
$\mathrm{rfHeight}(S(\mathrm{pt}(a, b))) = 2(a^2 - ab + 2b^2)$! -/
lemma rfHeight_pt_exact (a b : ℤ) :
    (rfHeight (pt a b).sqRat : ℤ) = 2 * (a ^ 2 - a * b + 2 * b ^ 2) := by
  let H : ℤ → ℤ → ℤ := fun u v => (rfHeight (pt u v).sqRat : ℤ)
  have hpar : ∀ u1 v1 u2 v2 : ℤ,
      H (u1 + u2) (v1 + v2) + H (u1 - u2) (v1 - v2) = 2 * H u1 v1 + 2 * H u2 v2 := by
    intro u1 v1 u2 v2
    dsimp only [H]
    exact_mod_cast rfHeight_pt_parallelogram u1 v1 u2 v2
  have h00 : H 0 0 = 0 := by dsimp only [H]; exact_mod_cast rfHeight_pt_zero_zero
  have h10 : H 1 0 = 2 := by dsimp only [H]; exact_mod_cast rfHeight_pt_one_zero
  have h01 : H 0 1 = 4 := by dsimp only [H]; exact_mod_cast rfHeight_pt_zero_one
  have h11 : H 1 1 = 4 := by dsimp only [H]; exact_mod_cast rfHeight_pt_one_one
  have hline : ∀ (f : ℤ → ℤ) (c : ℤ),
      (∀ n : ℤ, f (n + 1) + f (n - 1) = 2 * f n + 2 * c) →
      ∀ n : ℤ, f n = c * n ^ 2 + (f 1 - f 0 - c) * n + f 0 := by
    intro f c hrec
    have hnat : ∀ k : ℕ, f (k : ℤ) = c * (k : ℤ) ^ 2 + (f 1 - f 0 - c) * (k : ℤ) + f 0 := by
      intro k
      induction k using Nat.strong_induction_on with
      | _ k ih =>
        match k with
        | 0 => simp
        | 1 => simp
        | m + 2 =>
          have h1 := ih (m + 1) (by omega)
          have h0 := ih m (by omega)
          have hr := hrec ((m : ℤ) + 1)
          have hEq1 : ((m + 2 : ℕ) : ℤ) = (m : ℤ) + 1 + 1 := by push_cast; ring
          have hEq0 : (m : ℤ) + 1 - 1 = (m : ℤ) := by ring
          have hEqm1 : ((m + 1 : ℕ) : ℤ) = (m : ℤ) + 1 := by push_cast; ring
          rw [hEqm1] at h1
          rw [hEq0] at hr
          rw [hEq1]
          linear_combination hr + 2 * h1 - h0
    have hneg_nat : ∀ k : ℕ, f (-(k : ℤ)) = c * (-(k : ℤ)) ^ 2 + (f 1 - f 0 - c) * (-(k : ℤ)) + f 0 := by
      intro k
      induction k using Nat.strong_induction_on with
      | _ k ih =>
        match k with
        | 0 => simp
        | 1 =>
          have hr := hrec 0
          simp only [zero_add, zero_sub] at hr
          push_cast; linear_combination hr
        | m + 2 =>
          have h1 := ih (m + 1) (by omega)
          have h0 := ih m (by omega)
          have hr := hrec (-((m : ℤ) + 1))
          have hEq2 : -((m + 2 : ℕ) : ℤ) = -((m : ℤ) + 1) - 1 := by push_cast; ring
          have hEq1 : -((m + 1 : ℕ) : ℤ) = -((m : ℤ) + 1) := by push_cast; ring
          have hEq0 : -((m : ℤ) + 1) + 1 = -(m : ℤ) := by ring
          rw [hEq1] at h1
          rw [hEq0] at hr
          rw [hEq2]
          linear_combination hr + 2 * h1 - h0
    intro n
    cases n with
    | ofNat k => exact hnat k
    | negSucc k =>
      have : Int.negSucc k = -((k + 1 : ℕ) : ℤ) := by omega
      rw [this]; exact hneg_nat (k + 1)
  -- Step 1: H(0, b) = 4 * b^2
  have h0b : ∀ v : ℤ, H 0 v = 4 * v ^ 2 := by
    intro v
    have h := hline (fun n => H 0 n) (H 0 1) (fun n => by
      have hp := hpar 0 n 0 1
      simpa using hp) v
    rw [h00, h01] at h
    linear_combination h
  -- Step 2: H(1, b) = 4 * b^2 - 2 * b + 2
  have h1b : ∀ v : ℤ, H 1 v = 4 * v ^ 2 - 2 * v + 2 := by
    intro v
    have h := hline (fun n => H 1 n) (H 0 1) (fun n => by
      have hp := hpar 1 n 0 1
      simpa using hp) v
    rw [h10, h11, h01] at h
    linear_combination h
  -- Step 3: H(a, b) along a for fixed b
  have hab := hline (fun n => H n b) (H 1 0) (fun n => by
    have hp := hpar n b 1 0
    simpa using hp) a
  rw [h0b b, h1b b, h10] at hab
  change H a b = _
  linear_combination hab

end A190969Mod
