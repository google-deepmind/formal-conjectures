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
# Erdős Problem 222: gaps between sums of two squares

Find good upper and lower bounds for the gaps between consecutive sums of two squares.
The sharp bounds remain open; the statements below record known partial results.

*References:*
- [Erdős Problem 222](https://www.erdosproblems.com/222)
- [BaCh47] R. P. Bambah and S. Chowla, *On numbers which can be expressed as a sum of two squares*.
  Proc. Nat. Inst. Sci. India (1947), 101–103.
- [Ri82] I. Richards, *On the gaps between numbers which are sums of two squares*.
  Adv. Math. 46 (1982), 1–2. [DOI](https://doi.org/10.1016/0001-8708(82)90051-2).
-/

@[expose] public section

namespace Erdos222

open Filter Asymptotics

/-- `n` is a sum of two squares of natural numbers (equivalently, of integers). -/
def IsSumTwoSq (n : ℕ) : Prop := ∃ a b : ℕ, n = a ^ 2 + b ^ 2

/-- The `k`-th sum of two squares, indexed from `0` (so `sumTwoSq 0 = 0`, `sumTwoSq 1 = 1`,
`sumTwoSq 2 = 2`, `sumTwoSq 3 = 4`, …). -/
noncomputable def sumTwoSq (k : ℕ) : ℕ := Nat.nth IsSumTwoSq k

/-- An explicit version of the Bambah–Chowla upper bound:
$n_{k+1} - n_k \le 2 + (64(n_k + 1))^{1/4}$. -/
@[category research solved, AMS 11, formal_proof using lean4 at
  "https://palomar-registry.org/entry.html?id=PALOMAR-2026-12-19-000256"]
theorem sumTwoSq_gap_le (k : ℕ) :
    ((sumTwoSq (k + 1) : ℝ) - sumTwoSq k) ≤ 2 + (64 * ((sumTwoSq k : ℝ) + 1)) ^ (1 / 4 : ℝ) := by
  sorry

/-- **Bambah–Chowla** (1947): $n_{k+1} - n_k \ll n_k^{1/4}$. -/
@[category research solved, AMS 11, formal_proof using lean4 at
  "https://palomar-registry.org/entry.html?id=PALOMAR-2026-12-19-000256"]
theorem sumTwoSq_gap_isBigO :
    (fun k => ((sumTwoSq (k + 1) : ℝ) - sumTwoSq k)) =O[atTop]
      fun k => ((sumTwoSq k : ℝ)) ^ (1 / 4 : ℝ) := by
  sorry

/-- The gaps `n_{k+1} - n_k` between consecutive sums of two squares are unbounded. -/
@[category research solved, AMS 11, formal_proof using lean4 at
  "https://palomar-registry.org/entry.html?id=PALOMAR-2026-12-19-000256"]
theorem sumTwoSq_gap_unbounded (L : ℕ) : ∃ k, L ≤ sumTwoSq (k + 1) - sumTwoSq k := by
  sorry

/-- Richards' logarithmic lower bound: for every real $c < 1/4$, there are arbitrarily large
indices $k$ at which the gap is at least $c \log n_k$. -/
@[category research solved, AMS 11]
theorem richards_lower_bound :
    ∀ c : ℝ, c < 1 / 4 →
      ∃ᶠ k in atTop, c * Real.log (sumTwoSq k) ≤ (sumTwoSq (k + 1) : ℝ) - sumTwoSq k := by
  refine fun c hc ↦ frequently_atTop.mpr fun K ↦ ?_
  have ht := Nat.tendsto_card_prime_modEq_mul_log_div_atTop (show Nat.Coprime 3 4 by decide)
  obtain ⟨n, hn, hN⟩ := ((eventually_gt_atTop (4 * sumTwoSq (K + 1))).and
    (((ht.comp tendsto_natCast_atTop_atTop).const_mul (8 * max c 0)).eventually (gt_mem_nhds
      (a := 1) (by norm_num [show Nat.totient 4 = 2 by decide]
                   grind)))).exists
  let S := (Finset.Ioc 0 n).filter fun p ↦ p.Prime ∧ p ≡ 3 [MOD 4]
  let P := ∏ p ∈ S, p ^ Nat.log p n
  have ho : Odd P := S.prod_induction _ Odd (fun _ _ ↦ Odd.mul) odd_one fun p hp ↦
    Odd.pow (Nat.odd_iff.mpr (by grind [Nat.ModEq]))
  have hi : (Set.ofPred IsSumTwoSq).Infinite :=
    Set.infinite_of_forall_exists_gt fun m ↦ ⟨m ^ 2 + 1 ^ 2, ⟨m, 1, rfl⟩, by nlinarith⟩
  have hm : StrictMono sumTwoSq := Nat.nth_strictMono hi
  obtain ⟨k, -, hl, hu⟩ := hm.tendsto_atTop.exists_le_lt_succ (a := 0) (x := P ^ 2 / 4)
    (by simp [sumTwoSq, Nat.nth_zero_of_zero (show IsSumTwoSq 0 from ⟨0, 0, rfl⟩)])
  let d := 4 * sumTwoSq (k + 1) - P ^ 2
  have hgap : ¬ d ≤ n := fun hdn ↦ by
    suffices IsSumTwoSq d by grind [IsSumTwoSq, Int.sq_emod_four]
    obtain ⟨x, y, hxy⟩ := Nat.nth_mem_of_infinite hi (k + 1)
    have H : IsSumTwoSq (P ^ 2 + d) := (show P ^ 2 + d = 4 * sumTwoSq (k + 1) by omega).symm ▸
      Nat.sq_add_sq_mul (show 4 = (2 : ℕ) ^ 2 + 0 ^ 2 by decide) hxy
    refine Nat.eq_sq_add_sq_iff.mpr fun p hp hp4 ↦ ?_
    obtain ⟨h, hd, h0⟩ := Nat.mem_primeFactors.mp hp
    have hpn := (Nat.le_of_mem_primeFactors hp).trans hdn
    have hP : p ^ Nat.log p n ∣ P := Finset.dvd_prod_of_mem _ (show p ∈ S by grind [Nat.ModEq])
    have h₁ := (dvd_pow_self p (Nat.log_pos h.one_lt hpn).ne').trans hP
    have h₂ := mul_dvd_mul ((pow_dvd_pow p ((multiplicity_le_nat_log d).trans
      (Nat.log_mono_right hdn))).trans hP) h₁
    rw [← pow_succ, ← sq] at h₂
    have he := Nat.eq_sq_add_sq_iff.mp H p (by grind [dvd_add, dvd_pow]) hp4
    simpa [Nat.padicValNat_def, multiplicity_eq_of_dvd_of_not_dvd
      (dvd_add ((pow_dvd_pow p (Nat.le_succ _)).trans h₂) (pow_multiplicity_dvd p d))
      (by simp [Nat.dvd_add_right h₂, Nat.pow_dvd_iff_le_multiplicity h.ne_one h0])] using he
  have hk : K < k := (add_lt_add_iff_right 1).mp (hm.lt_iff_lt.mp (by omega))
  refine ⟨k, hk.le, ?_⟩
  have hP : P ≤ n ^ S.card := S.prod_le_pow_card _ n fun p _ ↦ Nat.pow_log_le_self p (by omega)
  grw [le_max_left c 0, Real.log_le_log (Nat.cast_pos.mpr (hm hk).bot_lt) (Nat.cast_le.mpr
    ((show sumTwoSq k ≤ P ^ 2 by omega).trans (Nat.pow_le_pow_left hP 2)))]
  simp [Real.log_pow, ← mul_div_assoc, div_lt_iff₀ ((Nat.cast_pos (α := ℝ)).2 hn.bot_lt)] at hN ⊢
  linarith [show (n : ℝ) + 4 * sumTwoSq k < 4 * sumTwoSq (k + 1) by exact_mod_cast (by omega)]

end Erdos222
