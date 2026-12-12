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
# Sum of squares of divisors of $n$

*References:*
- [A001157](https://oeis.org/A001157)
-/

@[expose] public section

namespace OeisA1157

/-- a n is the sum of squares of divisors of $n$. -/
def a (n : ℕ) : ℕ :=
  n.divisors.sum fun d => d ^ 2

@[category test, AMS 11]
theorem a_1 : a 1 = 1 := by rfl

@[category test, AMS 11]
theorem a_2 : a 2 = 5 := by rfl

@[category test, AMS 11]
theorem a_3 : a 3 = 10 := by rfl

@[category test, AMS 11]
theorem a_4 : a 4 = 21 := by rfl

@[category test, AMS 11]
theorem a_5 : a 5 = 26 := by rfl

open Nat Finset ArithmeticFunction

/-- Reindexing by complementary divisors gives the reciprocal sum in Sun's formulation. -/
@[category API, AMS 11]
theorem sigma_div_pow_eq_sum {n : ℕ} (hn : 0 < n) (k : ℕ) :
    (sigma k n : ℚ) / n ^ k = ∑ d ∈ n.divisors, 1 / (d : ℚ) ^ k := by
  rw [sigma_eq_sum_div, Nat.cast_sum, div_eq_mul_inv, sum_mul]
  refine sum_congr rfl fun d hd ↦ ?_
  have hd' := Nat.pos_of_mem_divisors hd
  rw [← div_eq_mul_inv, Nat.cast_pow, div_eq_div_iff (by positivity) (by positivity), one_mul,
    ← mul_pow, ← Nat.cast_mul, Nat.div_mul_cancel (mem_divisors.mp hd).1]

/-- For $k \ge 2$ all ratios in Sun's conjecture have integer part one. -/
@[category API, AMS 11]
theorem floor_sigma_div_pow {n k : ℕ} (hn : 0 < n) (hk : 2 ≤ k) :
    ⌊(sigma k n : ℚ) / n ^ k⌋ = 1 := by
  rw [sigma_div_pow_eq_sum hn, Int.floor_eq_iff, Int.cast_one]
  constructor
  · simpa using single_le_sum (f := fun d : ℕ ↦ 1 / (d : ℚ) ^ k)
      (fun _ _ ↦ by positivity) (Nat.one_mem_divisors.mpr hn.ne')
  · have hsub : n.divisors ⊆ Ico 1 (n + 1) :=
      fun _ hd ↦ mem_Ico.mpr ⟨Nat.pos_of_mem_divisors hd, Nat.lt_succ_of_le (divisor_le hd)⟩
    calc
      _ ≤ ∑ d ∈ Ico 1 (n + 1), 1 / (d : ℚ) ^ k :=
        sum_le_sum_of_subset_of_nonneg hsub (by intros; positivity)
      _ ≤ ∑ d ∈ Ico 1 (n + 1), ((-2 : ℚ) / ↑(d + 1) - (-2 : ℚ) / d) := by
        refine sum_le_sum fun d hd ↦ ?_
        have hd' : (1 : ℚ) ≤ d := by exact_mod_cast (mem_Ico.mp hd).1
        have hd0 : (0 : ℚ) < d := by linarith
        apply (one_div_le_one_div_of_le (by positivity) (pow_le_pow_right₀ hd' hk)).trans
        push_cast
        rw [div_sub_div _ _ (by positivity) (by positivity),
          div_le_div_iff₀ (by positivity) (by positivity)]
        nlinarith
      _ = (-2 : ℚ) / ↑(n + 1) - (-2 : ℚ) / ↑(1 : ℕ) :=
        sum_Ico_sub (fun d : ℕ ↦ (-2 : ℚ) / d) (by omega)
      _ < 1 + 1 := by
        have h : (-2 : ℚ) / ↑(n + 1) < 0 := div_neg_of_neg_of_pos (by norm_num) (by positivity)
        norm_num
        push_cast at h
        linarith

/-- Equal fractional parts give exactly the integer cross-product equation. -/
@[category API, AMS 11]
theorem fract_sigma_div_pow_eq_iff {m n k : ℕ} (hm : 0 < m) (hn : 0 < n) (hk : 2 ≤ k) :
    Int.fract ((sigma k m : ℚ) / m ^ k) = Int.fract ((sigma k n : ℚ) / n ^ k) ↔
      sigma k m * n ^ k = sigma k n * m ^ k := by
  rw [Int.fract, Int.fract, floor_sigma_div_pow hm hk, floor_sigma_div_pow hn hk,
    sub_left_inj, div_eq_div_iff (by positivity) (by positivity)]
  norm_cast

/-- A number coprime to its divisor sum cannot occur in a counterexample. -/
@[category API, AMS 11]
theorem fract_ne_of_coprime {m n k : ℕ} (hm : 0 < m) (hn : 0 < n) (hk : 2 ≤ k)
    (hne : m ≠ n) (hcop : m.Coprime (sigma k m)) :
    Int.fract ((sigma k m : ℚ) / m ^ k) ≠ Int.fract ((sigma k n : ℚ) / n ^ k) := by
  intro h
  have heq := (fract_sigma_div_pow_eq_iff hm hn hk).mp h
  have hmn : m ∣ n := by
    apply (Nat.pow_dvd_pow_iff (by omega : k ≠ 0)).mp
    apply (hcop.pow_left k).dvd_of_dvd_mul_left
    rw [heq]
    exact dvd_mul_left _ _
  have hn' : n ∉ m.divisors :=
    fun hmem ↦ hne (Nat.dvd_antisymm hmn (mem_divisors.mp hmem).1)
  rw [Int.fract, Int.fract, floor_sigma_div_pow hm hk, floor_sigma_div_pow hn hk,
    sub_left_inj, sigma_div_pow_eq_sum hm, sigma_div_pow_eq_sum hn] at h
  exact (sum_lt_sum_of_subset (Nat.divisors_subset_of_dvd hn.ne' hmn)
    (Nat.mem_divisors_self n hn.ne') hn' (by positivity) (by intros; positivity)).ne h

/-- Sun's distinctness assertion whenever one of the inputs is a prime power. -/
@[category API, AMS 11]
theorem fract_ne_prime_pow {p e n k : ℕ} (hp : p.Prime) (hn : 0 < n)
    (hk : 2 ≤ k) (hne : p ^ e ≠ n) :
    Int.fract ((sigma k (p ^ e) : ℚ) / (↑(p ^ e : ℕ) ^ k : ℚ)) ≠
      Int.fract ((sigma k n : ℚ) / n ^ k) := by
  refine fract_ne_of_coprime (pow_pos hp.pos e) hn hk hne (Nat.Coprime.pow_left e ?_)
  rw [hp.coprime_iff_not_dvd, sigma_apply_prime_pow hp, sum_range_succ', zero_mul, pow_zero]
  exact fun h ↦ hp.not_dvd_one ((Nat.dvd_add_right (Finset.dvd_sum fun i _ ↦
    dvd_pow_self _ (Nat.mul_pos (Nat.succ_pos i) (by omega : 0 < k)).ne')).mp h)

/-- On coprime indices the common ratio would be an integer, hence equal to one. -/
@[category API, AMS 11]
theorem fract_ne_of_coprime_indices {m n k : ℕ} (hm : 0 < m) (hn : 0 < n) (hk : 2 ≤ k)
    (hne : m ≠ n) (hcop : m.Coprime n) :
    Int.fract ((sigma k m : ℚ) / m ^ k) ≠ Int.fract ((sigma k n : ℚ) / n ^ k) := by
  intro h
  have heq := (fract_sigma_div_pow_eq_iff hm hn hk).mp h
  have hunit {u : ℕ} (hu : 0 < u) (hd : u ^ k ∣ sigma k u) : u = 1 := by
    by_contra hne'
    obtain ⟨j, hj⟩ := hd
    apply fract_ne_of_coprime Nat.one_pos hu hk (Ne.symm hne') (Nat.coprime_one_left _)
    rw [hj, Nat.cast_mul, Nat.cast_pow, mul_div_cancel_left₀ _ (by positivity)]
    simp
  have hm' : m ^ k ∣ sigma k m := by
    apply (hcop.pow k k).dvd_of_dvd_mul_right
    rw [heq]
    exact dvd_mul_left _ _
  have hn' : n ^ k ∣ sigma k n := by
    apply (hcop.symm.pow k k).dvd_of_dvd_mul_right
    rw [← heq]
    exact dvd_mul_left _ _
  exact hne ((hunit hm hm').trans (hunit hn hn').symm)

/-- The fractional parts in Sun's conjecture are pairwise distinct on squarefree inputs. -/
@[category API, AMS 11]
theorem fract_ne_of_squarefree {m n k : ℕ} (hm : Squarefree m) (hn : Squarefree n)
    (hk : 2 ≤ k) (hne : m ≠ n) :
    Int.fract ((sigma k m : ℚ) / m ^ k) ≠ Int.fract ((sigma k n : ℚ) / n ^ k) := by
  intro h
  have heq := (fract_sigma_div_pow_eq_iff hm.ne_zero.bot_lt hn.ne_zero.bot_lt hk).mp h
  obtain ⟨g, a, b, hg, hab, rfl, rfl⟩ := Nat.exists_coprime'
    (Nat.gcd_pos_of_pos_left n hm.ne_zero.bot_lt)
  have ha := hm.of_mul_left.ne_zero.bot_lt
  have hb := hn.of_mul_left.ne_zero.bot_lt
  apply fract_ne_of_coprime_indices ha hb hk (fun e ↦ hne (congrArg (· * g) e)) hab
  rw [fract_sigma_div_pow_eq_iff ha hb hk]
  rw [isMultiplicative_sigma.map_mul_of_coprime (Nat.coprime_of_squarefree_mul hm),
    isMultiplicative_sigma.map_mul_of_coprime (Nat.coprime_of_squarefree_mul hn),
    mul_pow, mul_pow, mul_mul_mul_comm, mul_mul_mul_comm (sigma k b)] at heq
  exact Nat.mul_right_cancel (Nat.mul_pos (sigma_pos_iff.mpr hg) (pow_pos hg k)) heq

/--
Conjecture: For each k = 2,3,..., all the rational numbers
$\frac{\sigma_k(n)}{n^k} = \sum_{d|n} \frac{1}{d^k}$ (n = 1,2,3,...) have pairwise distinct
fractional parts. - Zhi-Wei Sun, Oct 15 2015
-/
@[category research open, AMS 11]
theorem conjecture :
  ∀ k : ℕ, 2 ≤ k →
    ∀ n₁ n₂ : ℕ, 0 < n₁ → 0 < n₂ → n₁ ≠ n₂ →
      Int.fract (↑((sigma k) n₁) / (↑n₁ ^ k : ℚ)) ≠
        Int.fract (↑((sigma k) n₂) / (↑n₂ ^ k : ℚ)) := by
  sorry

end OeisA1157
