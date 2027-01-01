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
# Erdős Problem 1095

*References:*
- [erdosproblems.com/1095](https://www.erdosproblems.com/1095)
- [EES74] Ecklund, Jr., E. F. and Erd\H{o}s, P. and Selfridge, J. L., A new function associated with
  the prime factors of {$(\sp{n}\sb{k})$}. Math. Comp. (1974), 647--649.
- [ELS93] Erdős, P. and Lacampagne, C. B. and Selfridge, J. L., Estimates of the least prime factor
  of a binomial coefficient. Math. Comp. (1993), 215--224.
- [GrRa96] Granville, Andrew and Ramaré, Olivier, Explicit bounds on exponential sums and the
  scarcity of squarefree binomial coefficients. Mathematika (1996), 73--107.
- [Ko99b] Konyagin, S. V., Estimates of the least prime factor of a binomial coefficient.
  Mathematika (1999), 41--55.
- [SSW20] Sorenson, Brianna and Sorenson, Jonathan and Webster, Jonathan, An algorithm and estimates
  for the {E}rdős-{S}elfridge function. (2020), 371--385.
-/

@[expose] public section

open Nat hiding log
open Real Filter
open scoped Asymptotics Topology

namespace Erdos1095

/--
Let $g(k)>k+1$ be the smallest $n$ such that all prime factors of $\binom{n}{k}$ are $>k$.
-/
noncomputable def g (k : ℕ) : ℕ := sInf {m | k + 1 < m ∧ k < (m.choose k).minFac}

def erdos_1095.answer : ℕ → ℝ := by sorry

/--
Let $g(k)>k+1$ be the smallest $n$ such that all prime factors of $\binom{n}{k}$ are $>k$.
Estimate $g(k)$.
-/
@[category research open, question value, AMS 11]
theorem erdos_1095 :
    (fun k ↦ (g k : ℝ)) =Θ[atTop] erdos_1095.answer := by
  sorry

/-- Ecklund, Erdős, and Selfridge [EES74] conjectured that
$\limsup_{k\to\infty} g(k+1)/g(k)=\infty$. -/
@[category research open, AMS 11]
theorem erdos_1095.variants.ratio_limsup :
    ∀ M : ℝ, ∃ᶠ k in atTop, M < (g (k + 1) : ℝ) / g k := by
  sorry

/-- Ecklund, Erdős, and Selfridge [EES74] conjectured that
$\liminf_{k\to\infty} g(k+1)/g(k)=0$. -/
@[category research open, AMS 11]
theorem erdos_1095.variants.ratio_liminf :
    ∀ ε > (0 : ℝ), ∃ᶠ k in atTop, (g (k + 1) : ℝ) / g k < ε := by
  sorry

/-- The current record is $g(k) \gg \exp(c(\log k)^2)$ for some $c>0$, due to Konyagin [Ko99b]. --/
@[category research solved, AMS 11]
theorem erdos_1095.variants.lower_solved :
    ∃ c > 0, (fun k : ℕ ↦ exp (c * log k ^ 2)) =O[atTop] fun k ↦ (g k : ℝ) := by
  sorry

/--
Ecklund, Erdős, and Selfridge [EES74] proved $g(k)\leq \exp((1+o(1))k)$.
-/
@[category research solved, AMS 11]
theorem erdos_1095.variants.upper_conjecture :
    ∃ f : ℕ → ℝ, Tendsto f atTop (𝓝 0) ∧ ∀ᶠ k in atTop, g k ≤ exp (k * (1 + f k)) := by
  have h := isEquivalent_primeCounting.trans_isLittleO (g₂ := id) (.of_tendsto_div_atTop
    (tendsto_log_atTop.congr' ((eventually_gt_atTop 1).mono fun x hx ↦ by simp [field])))
  have ht := h.tendsto_div_nhds_zero.comp tendsto_natCast_atTop_atTop
  have hf := (tendsto_log_lcmUpto_div_atTop.add
    ((ht.sqrt.add (tendsto_const_div_atTop_nhds_zero_nat 1)).const_mul (log 4 + 5))).sub_const 1
  simp at hf
  refine ⟨_, hf, (eventually_ge_atTop 2).mono fun k hk ↦ ?_⟩
  let b := (k.primeCounting * k).sqrt + 1
  have hd {i n : ℕ} (h : 1 ≤ i ∧ i ≤ n) := Finset.dvd_lcm (f := id) (Finset.mem_Icc.mpr h)
  let A (i : ℕ) := k.lcmUpto / i * b.lcmUpto
  let f (x : ℕ × ℕ) := ((-(A (x.1 * x.2) : ZMod x.1))⁻¹).val
  obtain ⟨t, ht, hn⟩ := Finset.exists_mem_notMem_of_card_lt_card (t := Finset.Icc 1 b)
    ((Finset.card_image_le (s := k.primesLE ×ˢ Finset.Icc 1 (k/b)) (f := f)).trans_lt (by
      simpa [b] using Nat.lt_of_mul_lt_mul_right ((Nat.mul_assoc ..).le.trans_lt
        ((Nat.mul_le_mul_left _ (Nat.div_mul_le_self k b)).trans_lt (Nat.lt_succ_sqrt _)))))
  rcases Finset.mem_Icc.mp ht, lcmUpto_pos k, lcmUpto_pos b with ⟨⟨ht₁, ht₂⟩, hL, hB⟩
  let m := k.lcmUpto * b.lcmUpto * t
  have hl := le_of_dvd (Nat.mul_pos hL hB) ((hd ⟨(by omega : 1 ≤ k), le_rfl⟩).mul_right _)
  have hm : k ≤ m := hl.trans (Nat.le_mul_of_pos_right _ ht₁)
  refine (Nat.cast_le.mpr (show g k ≤ m+k from Nat.sInf_le
    ⟨by omega, lt_of_not_ge fun hpk ↦ ?_⟩)).trans ?_
  · let p := ((m + k).choose k).minFac
    have hp : p.Prime := minFac_prime (by grind only [choose_eq_one_iff])
    have he (i) (hi : i < k) := Nat.mul_div_cancel' (hd ⟨succ_pos i, hi⟩)
    have eq : (m + k).choose k = ∏ i ∈ Finset.range k, (A (i+1)*t+1) := by
      rw [← Nat.mul_right_inj (factorial_ne_zero k), ← ascFactorial_eq_factorial_mul_choose,
      ascFactorial_eq_prod_range, ←Finset.prod_range_add_one_eq_factorial, ←Finset.prod_mul_distrib]
      exact Finset.prod_congr rfl fun i hi ↦ by grind only [lcmUpto, Finset.mem_range, id]
    obtain ⟨i, hi, hi'⟩ := ((prime_iff.mp hp).dvd_finsetProd_iff _).mp
      (eq ▸ (show p ∣ (m + k).choose k from minFac_dvd _))
    have ha : ¬p ∣ A (i+1) := fun h ↦ hp.not_dvd_one ((Nat.dvd_add_right (h.mul_right t)).mp hi')
    have hb : b < p := lt_of_not_ge fun h ↦ ha (dvd_mul_of_dvd_right (hd ⟨hp.pos,h⟩) _)
    obtain ⟨j, hj⟩ : p ∣ i+1 := (hp.dvd_mul.mp ((he i (Finset.mem_range.mp hi)).symm ▸
      hd ⟨hp.pos,hpk⟩ : p ∣ (i+1)*(k.lcmUpto/(i+1)))).resolve_right fun h ↦ ha (h.mul_right _)
    refine hn (Finset.mem_image.mpr ⟨(p, j), Finset.mem_product.mpr ⟨mem_primesLE.mpr ⟨hpk,hp⟩,
      Finset.mem_Icc.mpr ⟨by nlinarith, (Nat.le_div_iff_mul_le (ht₁.trans ht₂)).mpr
        (by nlinarith [Finset.mem_range.mp hi])⟩⟩, ?_⟩)
    have : Fact p.Prime := ⟨hp⟩
    rw [← ZMod.natCast_eq_zero_iff, Nat.cast_add, Nat.cast_mul, Nat.cast_one] at hi'
    simp only [f, ← hj, inv_eq_of_mul_eq_one_right (a := -(A (i+1) : ZMod p)) (b := (t : ZMod p))
      (by rwa [neg_mul, neg_eq_iff_add_eq_zero]), ZMod.val_natCast_of_lt (ht₂.trans_lt hb)]
  have hb : (b : ℝ) ≤ k * (√(k.primeCounting : ℝ) / √k + (k : ℝ)⁻¹) := by
    rw [mul_add, mul_inv_cancel₀ (by positivity), mul_div_left_comm, div_sqrt]
    simpa [b, mul_comm] using (Real.nat_sqrt_le_real_sqrt (a := k.primeCounting * k))
  refine (Nat.cast_le.mpr (Nat.add_le_add (Nat.mul_le_mul_left _ ht₂) hl)).trans ?_
  rw [← Nat.mul_succ, Nat.cast_mul, Nat.cast_mul, Nat.cast_succ,
    ← log_le_iff_le_exp (by positivity), log_mul (by positivity) (by positivity),
    log_mul (by positivity) (by positivity), add_sub_cancel, mul_add,
    mul_div_cancel₀ _ (by positivity), ← Chebyshev.psi_eq_log_lcmUpto b]
  linarith [log_le_sub_one_of_pos (show (0:ℝ) < b+1 by positivity), Chebyshev.psi_le_const_mul_self
    (Nat.cast_nonneg b), mul_le_mul_of_nonneg_left hb (show 0 ≤ log 4 + 5 by positivity)]

/--
Erdős, Lacampagne, and Selfridge [ELS93] write 'it is clear to every right-thinking person' that
$g(k)\geq\exp(c\frac{k}{\log k})$ for some constant $c>0$.
-/
@[category research open, AMS 11]
theorem erdos_1095.variants.lower_conjecture : ∃ c > 0, ∀ᶠ k in atTop, g k ≥ exp (c * k / log k) := by
  sorry

/--
Sorenson, Sorenson, and Webster [SSWE20] give heuristic evidence that $\log g(k) \asymp \frac{k}{\log k}$.
-/
@[category research open, AMS 11]
theorem erdos_1095.variants.log_equivalent :
    (fun k ↦ log (g k)) =Θ[atTop] (fun k ↦ (k : ℝ) / log k) := by
  sorry

end Erdos1095
