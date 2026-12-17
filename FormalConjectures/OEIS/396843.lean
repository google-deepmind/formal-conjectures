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
# A compositional generating function

The ordinary generating function satisfies $A(xA(x)-3xA(x)^2)=x^2$,
with $A(0)=0$ and $a(1)=1$. Its coefficients form OEIS A396843.

*References:*
- [A396843](https://oeis.org/A396843), Paul D. Hanna, 2026.
- ElonSG / the-omega-institute/trureturing, [Earlier Lean proof](https://github.com/the-omega-institute/trureturing/pull/6773).
- [Li26] Wentao Li, [Integral construction and oddness](https://github.com/VictorLiwentao/lean-oeis-proofs/blob/1cc54d7f3ecfdcea49625ce31c8df3e22d4c6146/proofs/independent-formalization/A396843/PROOF.md), 2026.
-/

@[expose] public section

namespace OeisA396843
open PowerSeries

/-- The normalized ordinary generating-function equation defining OEIS A396843. -/
def SourceEquation (A : PowerSeries ℤ) : Prop :=
  constantCoeff A = 0 ∧ coeff 1 A = 1 ∧
    A.subst (X * A - 3 * X * A ^ 2) = X ^ 2

/-- The normalized generating series of OEIS A396843. -/
noncomputable def series : PowerSeries ℤ := Classical.epsilon SourceEquation

/-- OEIS A396843, extended by $a(0)=0$ outside its offset-one domain. -/
noncomputable def a (n : ℕ) : ℤ := coeff n series

/-- The defining equation has a unique normalized integral solution; see [Li26]. -/
@[category API, AMS 11 13,
  formal_proof using lean4 at "https://palomar-registry.org/entry.html?id=PALOMAR-2026-11-13-000016"]
theorem source_existence : ∃! A : PowerSeries ℤ, SourceEquation A := by
  sorry

/-- The selected series satisfies the defining equation and normalization. -/
@[category API, AMS 11 13]
theorem series_spec : SourceEquation series :=
  Classical.epsilon_spec source_existence.exists

@[category test, AMS 11]
theorem a_0 : a 0 = 0 := by
  simpa [a, coeff_zero_eq_constantCoeff] using series_spec.1

@[category test, AMS 11]
theorem a_1 : a 1 = 1 := series_spec.2.1

private noncomputable def B : PowerSeries ℤ := X * series - 3 * X * series ^ 2

@[category API, AMS 11]
private lemma coeff_mul_range (n : ℕ) (f g : PowerSeries ℤ) :
    coeff n (f * g) = ∑ k ∈ Finset.range (n + 1), coeff k f * coeff (n - k) g := by
  rw [coeff_mul, Finset.Nat.sum_antidiagonal_eq_sum_range_succ (fun i j => coeff i f * coeff j g)]

@[category API, AMS 11]
private lemma coeff_B_succ (n : ℕ) :
    coeff (n + 1) B = a n - 3 * ∑ k ∈ Finset.range (n + 1), a k * a (n - k) := by
  have h3 : (3 : PowerSeries ℤ) * X * series ^ 2 = (3 : ℤ) • (X * series ^ 2) := by
    rw [zsmul_eq_mul, Int.cast_ofNat, mul_assoc]
  rw [B, h3, map_sub, map_zsmul, coeff_succ_X_mul, coeff_succ_X_mul, sq, coeff_mul_range]
  simp [a]

@[category API, AMS 11]
private lemma coeff_B_zero : coeff 0 B = 0 := by simp [B]

@[category API, AMS 11]
private lemma coeff_B_one : coeff 1 B = 0 := by simp [coeff_B_succ, a_0]

@[category API, AMS 11]
private lemma coeff_B_pow_eq_zero {d e : ℕ} (h : e < 2 * d) : coeff e (B ^ d) = 0 := by
  induction d generalizing e with
  | zero => omega
  | succ d ih =>
    rw [pow_succ, coeff_mul_range]
    refine Finset.sum_eq_zero fun k hk => ?_
    have hke : k < e + 1 := Finset.mem_range.mp hk
    by_cases hk2 : e - k < 2
    · interval_cases (e - k)
      · simp [coeff_B_zero]
      · simp [coeff_B_one]
    · simp [ih (e := k) (by omega)]

@[category API, AMS 11]
private lemma subst_coeff_eq_zero {e : ℕ} (he : 3 ≤ e) :
    ∑ d ∈ Finset.range (e / 2 + 1), a d * coeff e (B ^ d) = 0 := by
  have hsub : HasSubst B := HasSubst.of_constantCoeff_zero
    (by change constantCoeff B = 0; simpa [coeff_zero_eq_constantCoeff] using coeff_B_zero)
  have h : coeff e (series.subst B) = coeff e (X ^ 2 : PowerSeries ℤ) :=
    congrArg (coeff e) series_spec.2.2
  rw [coeff_subst' hsub, coeff_X_pow, ite_eq_right (by omega)] at h
  rw [← h, finsum_eq_sum_of_support_subset _ (s := Finset.range (e / 2 + 1))]
  · simp [a]
  · intro d hd
    simp only [Function.mem_support, ne_eq, smul_eq_mul] at hd
    simp only [Finset.coe_range, Set.mem_Iio]
    by_contra hge
    exact hd (by rw [coeff_B_pow_eq_zero (by omega), mul_zero])

@[category test, AMS 11]
theorem a_2 : a 2 = 3 := by
  have h := subst_coeff_eq_zero (e := 3) (by omega)
  norm_num [Finset.sum_range_succ, coeff_B_succ, a_0, a_1] at h
  omega

@[category test, AMS 11]
theorem a_3 : a 3 = 15 := by
  have h := subst_coeff_eq_zero (e := 4) (by omega)
  have hB2 : coeff 2 B = 1 := by simp [coeff_B_succ, Finset.sum_range_succ, a_0, a_1]
  have hB2_4 : coeff 4 (B ^ 2) = 1 := by
    rw [sq, coeff_mul_range]; simp [Finset.sum_range_succ, coeff_B_zero, coeff_B_one, hB2]
  norm_num [Finset.sum_range_succ, coeff_B_succ, a_0, a_1, a_2, hB2_4] at h
  omega

@[category test, AMS 11]
theorem a_4 : a 4 = 117 := by
  have h := subst_coeff_eq_zero (e := 5) (by omega)
  have hB2 : coeff 2 B = 1 := by simp [coeff_B_succ, Finset.sum_range_succ, a_0, a_1]
  have hB3 : coeff 3 B = 0 := by norm_num [coeff_B_succ, Finset.sum_range_succ, a_0, a_1, a_2]
  have hB2_5 : coeff 5 (B ^ 2) = 0 := by
    rw [sq, coeff_mul_range]; simp [Finset.sum_range_succ, coeff_B_zero, coeff_B_one, hB2, hB3]
  norm_num [Finset.sum_range_succ, coeff_B_succ, a_0, a_1, a_2, a_3, hB2_5] at h
  omega

@[category test, AMS 11]
theorem a_5 : a 5 = 975 := by
  have h := subst_coeff_eq_zero (e := 6) (by omega)
  have hB2 : coeff 2 B = 1 := by simp [coeff_B_succ, Finset.sum_range_succ, a_0, a_1]
  have hB3 : coeff 3 B = 0 := by norm_num [coeff_B_succ, Finset.sum_range_succ, a_0, a_1, a_2]
  have hB4 : coeff 4 B = -3 := by
    norm_num [coeff_B_succ, Finset.sum_range_succ, a_0, a_1, a_2, a_3]
  have hB2_4 : coeff 4 (B ^ 2) = 1 := by
    rw [sq, coeff_mul_range]; simp [Finset.sum_range_succ, coeff_B_zero, coeff_B_one, hB2]
  have hB2_6 : coeff 6 (B ^ 2) = -6 := by
    rw [sq, coeff_mul_range]
    norm_num [Finset.sum_range_succ, coeff_B_zero, coeff_B_one, hB2, hB3, hB4]
  have hB3_6 : coeff 6 (B ^ 3) = 1 := by
    rw [pow_succ, coeff_mul_range]
    simp [Finset.sum_range_succ, coeff_B_zero, coeff_B_one, hB2, hB2_4, coeff_B_pow_eq_zero]
  norm_num [Finset.sum_range_succ, coeff_B_succ, a_0, a_1, a_2, a_3, a_4, hB2_6, hB3_6] at h
  omega

/--
"Conjecture: all terms are odd."
- Paul D. Hanna, Jul 01 2026.

An earlier Lean parity proof appears in `the-omega-institute/trureturing` PR #6773.
Wentao Li's formalization also proves integral existence and uniqueness; see [Li26].
AI assistance was used for development and verification.
-/
@[category research solved, AMS 11,
  formal_proof using lean4 at "https://palomar-registry.org/entry.html?id=PALOMAR-2026-11-13-000016"]
theorem conjecture (n : ℕ) (hn : 1 ≤ n) : Odd (a n) := by
  sorry

end OeisA396843
