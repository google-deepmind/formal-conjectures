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
# Erdős Problem 893

*References:*
- [erdosproblems.com/893](https://www.erdosproblems.com/893)
- [KoLu25] V. Kovač and F. Luca, On the number of divisors of Mersenne numbers. arXiv:2506.04883 (2025).
-/

@[expose] public section

open Filter Finset
open scoped ArithmeticFunction.sigma

namespace Erdos893

/--
Definition of function $f(n) := \sum_{1\leq k\leq n}\tau(2^k-1)$.
Here $\tau$ is the divisor counting function, which is `σ 0` in mathlib.
-/
def f (n : ℕ) : ℕ :=  ∑ k ∈ Finset.Icc 1 n, σ 0 (2^k - 1)

/--
Does the limit $\lim_{n\to\infty} \frac{f(2n)}{f(n)}$ tend to infinity?

(Other finite limits have been ruled out by [KoLu25], see below)
-/
@[category research open, question, AMS 5]
theorem erdos_893 :
    Tendsto (fun n : ℕ => (f (2 * n) : ℝ) / (f n : ℝ)) atTop atTop := by
  sorry


/-- `2^m - 1` and `2^m + 1` are coprime for `m > 0`. -/
@[category API, AMS 11]
private lemma two_pow_sub_one_coprime_add_one {m : ℕ} (hm : 0 < m) :
    Nat.Coprime (2 ^ m - 1) (2 ^ m + 1) := by
  have h2 : 2 ≤ 2 ^ m := Nat.le_self_pow hm.ne' 2
  have hodd : Odd (2 ^ m - 1) := by
    have : Even (2 ^ m) := Nat.even_pow.2 ⟨even_two, hm.ne'⟩
    obtain ⟨k, hk⟩ := this
    exact ⟨k - 1, by omega⟩
  have : 2 ^ m + 1 = 2 + (2 ^ m - 1) := by omega
  rw [this, Nat.coprime_add_self_right, Nat.coprime_two_right]
  exact hodd

/-- `τ(2^(2m) - 1) = τ(2^m - 1) τ(2^m + 1)`. -/
@[category API, AMS 11]
private lemma tau_two_mul (m : ℕ) :
    σ 0 (2 ^ (2 * m) - 1) = σ 0 (2 ^ m - 1) * σ 0 (2 ^ m + 1) := by
  rcases Nat.eq_zero_or_pos m with rfl | hm
  · simp
  have h1 : 1 ≤ 2 ^ m := Nat.one_le_two_pow
  have : 2 ^ (2 * m) - 1 = (2 ^ m - 1) * (2 ^ m + 1) := by
    rw [pow_mul', sq]
    zify [h1, Nat.one_le_two_pow (n := m) |>.trans (Nat.le_mul_self _)]
    ring
  rw [this, ArithmeticFunction.isMultiplicative_sigma.map_mul_of_coprime
    (two_pow_sub_one_coprime_add_one hm)]

/-- `τ(2^(2^i 3^t) + 1) ≥ t + 1`. -/
@[category API, AMS 11]
private lemma tau_add_one_ge (i t : ℕ) : t + 1 ≤ σ 0 (2 ^ (2 ^ i * 3 ^ t) + 1) := by
  rw [ArithmeticFunction.sigma_zero_apply]
  have hinj : Set.InjOn (fun s => 2 ^ (2 ^ i * 3 ^ s) + 1) (range (t + 1) : Set ℕ) := by
    intro a _ b _ h
    simp only [add_left_inj] at h
    exact Nat.pow_right_injective (by norm_num : 2 ≤ 3)
      (Nat.eq_of_mul_eq_mul_left (by positivity) (Nat.pow_right_injective le_rfl h))
  calc t + 1 = #((range (t + 1)).image fun s => 2 ^ (2 ^ i * 3 ^ s) + 1) := by
        rw [card_image_of_injOn hinj, card_range]
    _ ≤ _ := by
      refine card_le_card fun d hd => ?_
      obtain ⟨s, hs, rfl⟩ := mem_image.1 hd
      rw [Nat.mem_divisors]
      refine ⟨?_, by positivity⟩
      have hst : s ≤ t := Nat.lt_succ_iff.1 (mem_range.1 hs)
      have hodd : Odd (3 ^ (t - s)) := Odd.pow (by decide)
      have := Odd.nat_add_dvd_pow_add_pow (2 ^ (2 ^ i * 3 ^ s)) 1 hodd
      rwa [one_pow, ← pow_mul, mul_assoc, ← pow_add, Nat.add_sub_cancel' hst] at this

/-- `τ(2^m - 1) > 0` for `m > 0`. -/
@[category API, AMS 11]
private lemma sigma_zero_two_pow_sub_one_pos {m : ℕ} (hm : 0 < m) : 0 < σ 0 (2 ^ m - 1) := by
  rw [ArithmeticFunction.sigma_zero_apply, card_pos, Nat.nonempty_divisors]
  have : 2 ≤ 2 ^ m := Nat.le_self_pow hm.ne' 2
  omega

/-- `τ(2^(2^j 3^t) - 1) ≥ (t+1)^j`. -/
@[category API, AMS 11]
private lemma pow_le_tau (t j : ℕ) : (t + 1) ^ j ≤ σ 0 (2 ^ (2 ^ j * 3 ^ t) - 1) := by
  induction j with
  | zero =>
    simp only [pow_zero, one_mul]
    exact sigma_zero_two_pow_sub_one_pos (m := 3 ^ t) (by positivity)
  | succ j ih =>
    rw [pow_succ, pow_succ, mul_comm (2 ^ j) 2, mul_assoc, tau_two_mul]
    exact Nat.mul_le_mul ih (tau_add_one_ge j t)

/-- A single term of the sum defining `f`. -/
@[category API, AMS 11]
private lemma tau_le_f {m : ℕ} (hm : 1 ≤ m) : σ 0 (2 ^ m - 1) ≤ f m :=
  single_le_sum (f := fun k => σ 0 (2 ^ k - 1)) (fun _ _ => Nat.zero_le _)
    (mem_Icc.2 ⟨hm, le_rfl⟩)

/--
Kovač and Luca [KoLu25] (building on a heuristic independently found by
Cambie (personal communication)) have shown that there is no finite limit, in that
$\lim_{n\to\infty} \frac{f(2n)}{f(n)}$ is unbounded.
-/
@[category research solved, AMS 5, formal_proof using lean4 at
  "https://palomar-registry.org/entry.html?id=PALOMAR-2026-12-04-000035"]
theorem erdos_893.variants.unbounded :
   ¬ BddAbove (Set.range fun n : ℕ => (f (2 * n) : ℝ) / f n) := by
  rintro ⟨B, hB⟩
  have hfpos : ∀ n, 1 ≤ n → (0 : ℝ) < f n := fun n hn => by
    exact_mod_cast (sigma_zero_two_pow_sub_one_pos (by omega)).trans_le (tau_le_f hn)
  have hstep : ∀ n, 1 ≤ n → (f (2 * n) : ℝ) ≤ B * f n := fun n hn => by
    have := hB ⟨n, rfl⟩
    rwa [div_le_iff₀ (hfpos n hn)] at this
  have hB0 : 0 < B := by
    have := hstep 1 le_rfl
    have h2 := hfpos 2 (by norm_num)
    have h1 := hfpos 1 le_rfl
    by_contra! hB0
    nlinarith
  set t := ⌈2 * B⌉₊
  have ht : 2 * B ≤ (t : ℝ) + 1 := (Nat.le_ceil _).trans (by linarith)
  have hiter : ∀ j, (f (2 ^ j * 3 ^ t) : ℝ) ≤ B ^ j * f (3 ^ t) := by
    intro j
    induction j with
    | zero => simp
    | succ j ih =>
      rw [pow_succ, mul_comm (2 ^ j) 2, mul_assoc, pow_succ]
      calc (f (2 * (2 ^ j * 3 ^ t)) : ℝ) ≤ B * f (2 ^ j * 3 ^ t) :=
            hstep _ (Nat.one_le_iff_ne_zero.2 (by positivity))
        _ ≤ B * (B ^ j * f (3 ^ t)) := by gcongr
        _ = B ^ j * B * f (3 ^ t) := by ring
  set F := f (3 ^ t)
  have key : ∀ j, (2 : ℝ) ^ j ≤ F := by
    intro j
    have h1 : ((t : ℝ) + 1) ^ j ≤ f (2 ^ j * 3 ^ t) := by
      exact_mod_cast (pow_le_tau t j).trans (tau_le_f (Nat.one_le_iff_ne_zero.2 (by positivity)))
    have h2 : (2 * B) ^ j ≤ ((t : ℝ) + 1) ^ j := by gcongr
    have h3 := h2.trans (h1.trans (hiter j))
    rw [mul_pow] at h3
    exact le_of_mul_le_mul_right (by linarith [h3]) (pow_pos hB0 j)
  have := key F
  have hlt : (F : ℝ) < 2 ^ F := by exact_mod_cast Nat.lt_two_pow_self
  linarith

end Erdos893
