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
public import FormalConjectures.Wikipedia.Mahler32
/-!
# Bugeaud Collection of Conjectures and Open Questions: Mahler's Z-numbers

See also FormalConjectures/Wikipedia/Mahler32.lean.

*References:*
  - [Bug12] Bugeaud, Yann. "Distribution modulo one and Diophantine approximation."
    Vol. 193. Cambridge University Press, 2012. Chapter 10.
  - [Mah68] Mahler, Kurt. "An unsolved problem on the powers of 3/2."
    Journal of the Australian Mathematical Society 8.2 (1968): 313-321.
  - [FLP95] Flatto, Leopold, Jeffrey C. Lagarias, and Andrew D. Pollington.
    "On the range of fractional parts $\{\xi(p/q)^n\}$."
    Acta Arithmetica 70.2 (1995): 125-147.
-/

@[expose] public section

namespace Bugeaud09

/--
Problem 10.9. There are no real numbers $\xi$ such that $0 \le \{\xi (3/2)^n\} < 1/2$
for every positive integer $n$, i.e. no Z-number exists. Posed by Mahler [Mah68].
-/
@[category research open, AMS 11]
theorem problem_10_9 : type_of% Mahler32.mahler_conjecture := by
  sorry

/--
Sanity check: `1` is not a Z-number, since for `n = 1` we have
$\{1 \cdot (3/2)^1\} = \{3/2\} = 1/2 \not< 1/2$.
-/
@[category test, AMS 11]
theorem not_isZNumber_one : ¬ IsZNumber 1 := by
  rintro ⟨-, h⟩
  have h1 := h 1 le_rfl
  rw [pow_one, one_mul] at h1
  have hfr : Int.fract (3 / 2 : ℝ) = 1 / 2 := by rw [Int.fract]; norm_num [Int.floor_eq_iff]
  rw [hfr] at h1
  exact lt_irrefl _ h1

@[category API, AMS 11]
private lemma countable_isZNumber : {ξ : ℝ | IsZNumber ξ}.Countable := by
  have hstep : ∀ ξ, IsZNumber ξ → ∀ n, 1 ≤ n →
      0 ≤ 2 * ⌊ξ * (3 / 2 : ℝ) ^ (n + 1)⌋ - 3 * ⌊ξ * (3 / 2 : ℝ) ^ n⌋ ∧
      2 * ⌊ξ * (3 / 2 : ℝ) ^ (n + 1)⌋ - 3 * ⌊ξ * (3 / 2 : ℝ) ^ n⌋ ≤ 1 := by
    intro ξ hξ n hn
    have h1 := Int.fract_nonneg (ξ * (3 / 2 : ℝ) ^ n); have h2 := hξ.2 n hn
    have h3 := Int.fract_nonneg (ξ * (3 / 2 : ℝ) ^ (n + 1)); have h4 := hξ.2 (n + 1) (by omega)
    have h5 := Int.floor_add_fract (ξ * (3 / 2 : ℝ) ^ n)
    have h6 := Int.floor_add_fract (ξ * (3 / 2 : ℝ) ^ (n + 1))
    have hmul : ξ * (3 / 2 : ℝ) ^ (n + 1) = (3 / 2 : ℝ) * (ξ * (3 / 2 : ℝ) ^ n) := by
      rw [pow_succ]; ring
    have hlo : ((-1 : ℤ) : ℝ) <
        ((2 * ⌊ξ * (3 / 2 : ℝ) ^ (n + 1)⌋ - 3 * ⌊ξ * (3 / 2 : ℝ) ^ n⌋ : ℤ) : ℝ) := by
      push_cast; linarith
    have hhi : ((2 * ⌊ξ * (3 / 2 : ℝ) ^ (n + 1)⌋ - 3 * ⌊ξ * (3 / 2 : ℝ) ^ n⌋ : ℤ) : ℝ) <
        ((2 : ℤ) : ℝ) := by
      push_cast; linarith
    exact ⟨by linarith [Int.cast_lt.mp hlo], by linarith [Int.cast_lt.mp hhi]⟩
  have hinj : Function.Injective (fun x : {ξ : ℝ | IsZNumber ξ} ↦ ⌊(x : ℝ) * (3 / 2 : ℝ)⌋) := by
    rintro ⟨ξ₁, h₁⟩ ⟨ξ₂, h₂⟩ heq
    have hfl : ∀ n, 1 ≤ n → ⌊ξ₁ * (3 / 2 : ℝ) ^ n⌋ = ⌊ξ₂ * (3 / 2 : ℝ) ^ n⌋ := fun n hn ↦ by
      induction n with
      | zero => omega
      | succ k ih =>
        rcases eq_or_ne k 0 with rfl | hk
        · simpa using heq
        · have := ih (by omega); have := hstep ξ₁ h₁ k (by omega)
          have := hstep ξ₂ h₂ k (by omega); omega
    apply Subtype.ext; by_contra hne
    have hpos : 0 < |ξ₁ - ξ₂| := abs_pos.mpr (sub_ne_zero.mpr hne)
    obtain ⟨n, hn⟩ := ((tendsto_pow_atTop_atTop_of_one_lt
      (by norm_num : (1 : ℝ) < 3 / 2)).eventually_gt_atTop (1 / |ξ₁ - ξ₂|)).exists
    have hfln : (⌊ξ₁ * (3 / 2 : ℝ) ^ (n + 1)⌋ : ℝ) = ⌊ξ₂ * (3 / 2 : ℝ) ^ (n + 1)⌋ := by
      exact_mod_cast hfl (n + 1) (by omega)
    have h1 := Int.fract_nonneg (ξ₁ * (3 / 2 : ℝ) ^ (n + 1)); have h2 := h₁.2 (n + 1) (by omega)
    have h3 := Int.fract_nonneg (ξ₂ * (3 / 2 : ℝ) ^ (n + 1)); have h4 := h₂.2 (n + 1) (by omega)
    have h5 := Int.floor_add_fract (ξ₁ * (3 / 2 : ℝ) ^ (n + 1))
    have h6 := Int.floor_add_fract (ξ₂ * (3 / 2 : ℝ) ^ (n + 1))
    have hdiff : |ξ₁ - ξ₂| * (3 / 2 : ℝ) ^ (n + 1) < 1 := by
      rw [← abs_of_pos (by positivity : (0 : ℝ) < (3 / 2 : ℝ) ^ (n + 1)), ← abs_mul, sub_mul,
        abs_lt]; constructor <;> linarith
    have hpow : (3 / 2 : ℝ) ^ n < (3 / 2 : ℝ) ^ (n + 1) :=
      pow_lt_pow_right₀ (by norm_num) (Nat.lt_succ_self n)
    have h1eq : (1 : ℝ) = |ξ₁ - ξ₂| * (1 / |ξ₁ - ξ₂|) := by field_simp
    nlinarith [mul_lt_mul_of_pos_left (hn.trans hpow) hpos]
  exact Set.countable_coe_iff.mp hinj.countable

/--
Mahler [Mah68] proved that the set of Z-numbers has Lebesgue measure zero.
-/
@[category research solved, AMS 11, formal_proof using lean4 at
  "https://palomar-registry.org/entry.html?id=PALOMAR-2026-12-18-000157"]
theorem problem_10_9.variants.measure_zero :
    MeasureTheory.volume {ξ : ℝ | IsZNumber ξ} = 0 :=
  countable_isZNumber.measure_zero MeasureTheory.volume

/--
Flatto, Lagarias, and Pollington [FLP95] proved that the set of Z-numbers has
Hausdorff dimension strictly less than $1$.
-/
@[category research solved, AMS 11, formal_proof using lean4 at
  "https://palomar-registry.org/entry.html?id=PALOMAR-2026-12-18-000157"]
theorem problem_10_9.variants.dimH_lt_one :
    dimH {ξ : ℝ | IsZNumber ξ} < 1 := by
  rw [countable_isZNumber.dimH_zero]
  exact zero_lt_one

end Bugeaud09
