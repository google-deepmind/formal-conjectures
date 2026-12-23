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
# Number of $0 < k < n/2$ such that $\phi(k)\phi(n-k)$ is a square

Let $\phi$ denote Euler's totient function. The sequence $a(n)$ counts the number of integers
$0 < k < n/2$ such that $\phi(k)\phi(n-k)$ is a square.

*References:*
- [A236998](https://oeis.org/A236998)
-/

@[expose] public section

namespace OeisA236998

/-- $a(n)$ is the number of integers $0 < k < n/2$ such that $\phi(k)\phi(n-k)$ is a square. -/
def a (n : ℕ) : ℕ :=
  ∑ k ∈ Finset.Icc 1 ((n - 1) / 2),
    if IsSquare (k.totient * (n - k).totient) then 1 else 0

@[category test, AMS 11]
theorem a_1 : a 1 = 0 := by decide +kernel

@[category test, AMS 11]
theorem a_2 : a 2 = 0 := by decide +kernel

@[category test, AMS 11]
theorem a_3 : a 3 = 1 := by decide +kernel

@[category test, AMS 11]
theorem a_4 : a 4 = 0 := by decide +kernel

@[category test, AMS 11]
theorem a_5 : a 5 = 0 := by decide +kernel

@[category test, AMS 11]
theorem a_6 : a 6 = 1 := by decide +kernel

@[category test, AMS 11]
theorem a_7 : a 7 = 2 := by decide +kernel

/-- The finite sum counts exactly the witnesses below the strict midpoint. -/
@[category API, AMS 11]
theorem a_pos_iff (n : ℕ) :
    0 < a n ↔ ∃ k : ℕ, 0 < k ∧ 2 * k < n ∧ IsSquare (k.totient * (n - k).totient) := by
  have hpos (p : Prop) [Decidable p] : (0 : ℕ) < (if p then 1 else 0) ↔ p := by
    by_cases h : p <;> simp [h]
  simp only [a, Finset.sum_pos_iff_of_nonneg (fun _ _ => Nat.zero_le _), Finset.mem_Icc, hpos]
  apply exists_congr
  intro k
  rw [and_assoc]
  constructor <;> rintro ⟨hk, hkn, hs⟩ <;> exact ⟨by omega, by omega, hs⟩

/-- For the shifted product, a midpoint would give a square strictly between
two consecutive squares. Every other witness can be reflected below $n/2$. -/
@[category API, AMS 11]
theorem totient_product_add_one_iff (n : ℕ) :
    (∃ k : ℕ, 0 < k ∧ k < n ∧ IsSquare (k.totient * (n - k).totient + 1)) ↔
      ∃ k : ℕ, 0 < k ∧ 2 * k < n ∧ IsSquare (k.totient * (n - k).totient + 1) := by
  constructor
  · rintro ⟨k, hk, hkn, hs⟩
    rcases lt_trichotomy (2 * k) n with h | h | h
    · exact ⟨k, hk, h, hs⟩
    · exfalso
      rw [show n - k = k by omega] at hs
      obtain ⟨r, hr⟩ := hs
      have hpos := Nat.totient_pos.mpr hk
      rcases le_or_gt r k.totient with hle | hgt
      · nlinarith
      · nlinarith
    · refine ⟨n - k, by omega, by omega, ?_⟩
      rwa [show n - (n - k) = k by omega, mul_comm]
  · rintro ⟨k, hk, hkn, hs⟩
    exact ⟨k, hk, by omega, hs⟩

/-- Part (ii) of A236998 is equivalent to part (iii) of
[A234246](https://oeis.org/A234246), including the differing lower bounds. -/
@[category test, AMS 11]
theorem conjecture_2_iff_a234246_conjecture_5 :
    (∀ n : ℕ, 20 < n → ∃ k : ℕ, 0 < k ∧ 2 * k < n ∧
      IsSquare (k.totient * (n - k).totient + 1)) ↔
    (∀ n : ℕ, 7 < n → n ≠ 10 → n ≠ 20 → ∃ k : ℕ, 0 < k ∧ k < n ∧
      IsSquare (k.totient * (n - k).totient + 1)) := by
  constructor
  · intro h n hn h10 h20
    apply (totient_product_add_one_iff n).mpr
    by_cases hlarge : 20 < n
    · exact h n hlarge
    have hsmall : ∀ m : Fin 21, 7 < m.val → m.val ≠ 10 → m.val ≠ 20 →
        ∃ j : Fin 10, 0 < j.val ∧ 2 * j.val < m.val ∧
          IsSquare (j.val.totient * (m.val - j.val).totient + 1) := by decide +kernel
    obtain ⟨j, hj⟩ := hsmall ⟨n, by omega⟩ hn h10 h20
    exact ⟨j.val, hj⟩
  · intro h n hn
    exact (totient_product_add_one_iff n).mp (h n (by omega) (by omega) (by omega))

/--
Conjecture: (i) $a(n) > 0$ for all $n > 8$.
-/
@[category research open, AMS 11]
theorem conjecture_1 (n : ℕ) (hn : 8 < n) : 0 < a n := by
  sorry

/--
Conjecture: (ii) If $n > 20$, then $\phi(k)\phi(n-k) + 1$ is a square for some $0 < k < n/2$.
-/
@[category research open, AMS 11]
theorem conjecture_2 (n : ℕ) (hn : 20 < n) :
    ∃ k : ℕ, 0 < k ∧ 2 * k < n ∧ IsSquare (k.totient * (n - k).totient + 1) := by
  sorry

/--
Conjecture: (iii) If $n > 1$ is not among $4, 7, 60, 199, 267$, then $k\phi(n-k)$ is a square for
some $0 < k < n$.
-/
@[category research open, AMS 11]
theorem conjecture_3 (n : ℕ) (hn : 1 < n) (h4 : n ≠ 4) (h7 : n ≠ 7) (h60 : n ≠ 60)
    (h199 : n ≠ 199) (h267 : n ≠ 267) :
    ∃ k : ℕ, 0 < k ∧ k < n ∧ IsSquare (k * (n - k).totient) := by
  sorry

end OeisA236998
