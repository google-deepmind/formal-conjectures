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
# Smallest $m > 0$ such that there are no primes between $nm$ and $n(m+1)$ inclusive.

Sierpinski's conjecture (1958) is precisely that a(n) >= n for all n.

*References:*
- [A110835](https://oeis.org/A110835)
-/

@[expose] public section

namespace OeisA110835

open Nat Set

/--
The primary defining sequence `a`.
$a(n)$ is the smallest $m > 0$ such that there are no primes between $n \cdot m$
and $n \cdot (m+1)$ inclusive.
-/
noncomputable def a (n : ℕ) : ℕ :=
  let IsPrimeFreeInterval (m : ℕ) : Prop :=
    ∀ p : ℕ, p.Prime → ¬ (n * m ≤ p ∧ p ≤ n * (m + 1))
  let s : Set ℕ := {m : ℕ | m > 0 ∧ IsPrimeFreeInterval m}
  sInf s

/-- Term theorems verifying the first few values of the sequence against the official OEIS b-file -/
@[category test, AMS 11]
theorem a_1 : a 1 = 8 := by
  dsimp [a]
  have hleast : IsLeast {m : ℕ | m > 0 ∧ ∀ p : ℕ, p.Prime → ¬ (1 * m ≤ p ∧ p ≤ 1 * (m + 1))} 8 := by
    constructor
    · simp only [mem_ofPred_eq, one_mul]
      refine ⟨by decide, ?_⟩
      intro p hp ⟨hge, hle⟩
      interval_cases p <;> revert hp <;> decide
    · rintro m ⟨hmpos, hfree⟩
      by_contra! hlt
      simp only [one_mul] at hfree
      interval_cases m
      · specialize hfree 2 (by decide); revert hfree; decide
      · specialize hfree 2 (by decide); revert hfree; decide
      · specialize hfree 3 (by decide); revert hfree; decide
      · specialize hfree 5 (by decide); revert hfree; decide
      · specialize hfree 5 (by decide); revert hfree; decide
      · specialize hfree 7 (by decide); revert hfree; decide
      · specialize hfree 7 (by decide); revert hfree; decide
  exact hleast.csInf_eq

@[category test, AMS 11]
theorem a_2 : a 2 = 4 := by
  dsimp [a]
  have hleast : IsLeast {m : ℕ | m > 0 ∧ ∀ p : ℕ, p.Prime → ¬ (2 * m ≤ p ∧ p ≤ 2 * (m + 1))} 4 := by
    constructor
    · simp only [mem_ofPred_eq]
      refine ⟨by decide, ?_⟩
      intro p hp ⟨hge, hle⟩
      interval_cases p <;> revert hp <;> decide
    · rintro m ⟨hmpos, hfree⟩
      by_contra! hlt
      interval_cases m
      · specialize hfree 2 (by decide); revert hfree; decide
      · specialize hfree 5 (by decide); revert hfree; decide
      · specialize hfree 7 (by decide); revert hfree; decide
  exact hleast.csInf_eq

@[category test, AMS 11]
theorem a_3 : a 3 = 8 := by
  dsimp [a]
  have hleast : IsLeast {m : ℕ | m > 0 ∧ ∀ p : ℕ, p.Prime → ¬ (3 * m ≤ p ∧ p ≤ 3 * (m + 1))} 8 := by
    constructor
    · simp only [mem_ofPred_eq]
      refine ⟨by decide, ?_⟩
      intro p hp ⟨hge, hle⟩
      interval_cases p <;> revert hp <;> decide
    · rintro m ⟨hmpos, hfree⟩
      by_contra! hlt
      interval_cases m
      · specialize hfree 3 (by decide); revert hfree; decide
      · specialize hfree 7 (by decide); revert hfree; decide
      · specialize hfree 11 (by decide); revert hfree; decide
      · specialize hfree 13 (by decide); revert hfree; decide
      · specialize hfree 17 (by decide); revert hfree; decide
      · specialize hfree 19 (by decide); revert hfree; decide
      · specialize hfree 23 (by decide); revert hfree; decide
  exact hleast.csInf_eq

/-- A factorial shift makes the aligned interval prime-free. -/
@[category API, AMS 11]
theorem factorial_witness (n L : ℕ) (hn : 0 < n) :
    ∀ p : ℕ, p.Prime →
      ¬ (n * ((3 * n).factorial * (L + 1) + 2) ≤ p ∧
         p ≤ n * ((3 * n).factorial * (L + 1) + 2 + 1)) := by
  intro p hp ⟨hl, hu⟩
  let q := n * ((3 * n).factorial * (L + 1))
  have hl' : q + 2 * n ≤ p := by
    simpa only [q, Nat.mul_add, Nat.mul_comm n 2] using hl
  have hu' : p ≤ q + 3 * n := by
    rw [Nat.mul_succ, Nat.mul_add, Nat.mul_comm n 2] at hu
    change p ≤ q + 2 * n + n at hu
    omega
  have hq : 0 < q := Nat.mul_pos hn (Nat.mul_pos (Nat.factorial_pos _) (by omega))
  let t := p - q
  have hqt : q + t = p := by dsimp [t]; omega
  have ht : 0 < t ∧ t ≤ 3 * n := by omega
  have ht_ne_one : t ≠ 1 := by omega
  have htp : t < p := by omega
  have hd : t ∣ q :=
    dvd_mul_of_dvd_right (dvd_mul_of_dvd_left (Nat.dvd_factorial ht.1 ht.2) _) _
  have hd' : t ∣ p := hqt ▸ Nat.dvd_add hd (dvd_refl t)
  exact (hp.eq_one_or_self_of_dvd t hd').elim ht_ne_one htp.ne

/-- Prime-free aligned intervals occur beyond every cutoff. -/
@[category API, AMS 11]
theorem exists_primeFreeInterval_after (n L : ℕ) (hn : 0 < n) :
    ∃ m > L, ∀ p : ℕ, p.Prime → ¬ (n * m ≤ p ∧ p ≤ n * (m + 1)) := by
  have hf : 1 ≤ (3 * n).factorial := Nat.factorial_pos _
  refine ⟨(3 * n).factorial * (L + 1) + 2, ?_, factorial_witness n L hn⟩
  have h := Nat.mul_le_mul_right (L + 1) hf
  omega

/-- The least positive aligned index exists and is bounded by a factorial. -/
@[category API, AMS 11]
theorem a_pos_and_le_factorial (n : ℕ) (hn : 0 < n) :
    0 < a n ∧ a n ≤ (3 * n).factorial + 2 := by
  let S : Set ℕ := {m | m > 0 ∧ ∀ p : ℕ, p.Prime → ¬ (n * m ≤ p ∧ p ≤ n * (m + 1))}
  have hS : (3 * n).factorial + 2 ∈ S := ⟨by omega, by simpa using factorial_witness n 0 hn⟩
  exact ⟨(Nat.sInf_mem ⟨_, hS⟩).1, Nat.sInf_le hS⟩

/--
Sierpinski's conjecture (1958) is precisely that $a(n) >= n$ for all $n$.
-/
@[category research open, AMS 11]
theorem conjecture : ∀ n > 0, a n ≥ n := by
  sorry

end OeisA110835
