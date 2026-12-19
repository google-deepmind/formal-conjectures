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
# Representations as $p + 2^x + 11 \cdot 2^y$ with $p \equiv 1 \pmod 6$

Number of ways to write the $n$-th positive odd integer in the form $p + 2^x + 11 \cdot 2^y$
with $p$ a prime congruent to $1 \bmod 6$ and $x, y$ positive integers.
$$a(n) = \left|\left\{(p, x, y) : p + 2^x + 11 \cdot 2^y = 2n - 1 \text{ with } p \text{ prime},
p \equiv 1 \pmod 6, x, y \in \mathbb{Z}^+\right\}\right|.$$

*References:*
- [A157237](https://oeis.org/A157237)
- Z.-W. Sun, "Mixed sums of primes and other terms", arXiv preprint
  [arXiv:0901.3075](https://arxiv.org/abs/0901.3075) [math.NT], 2009.-/

@[expose] public section

namespace OeisA157237

/-- Number of representations of $2n - 1$ as $p + 2^x + 11 \cdot 2^y$ with $p \equiv 1 \pmod 6$. -/
def a (n : ℕ) : ℕ :=
  if n = 0 then 0
  else
    let N := 2 * n - 1
    ∑ x ∈ Finset.Icc 1 N,
    ∑ y ∈ Finset.Icc 1 N,
      if 2 ^ x + 11 * 2 ^ y < N ∧
         (N - (2 ^ x + 11 * 2 ^ y)).Prime ∧
         (N - (2 ^ x + 11 * 2 ^ y)) % 6 = 1 then 1 else 0

/-- Value of the sequence `a` at 1. -/
@[category test, AMS 11]
theorem a_1 : a 1 = 0 := by decide

/-- Value of the sequence `a` at 2. -/
@[category test, AMS 11]
theorem a_2 : a 2 = 0 := by decide

/-- Value of the sequence `a` at 16. -/
@[category test, AMS 11]
theorem a_16 : a 16 = 1 := by decide

/-- Value of the sequence `a` at 17. -/
@[category test, AMS 11]
theorem a_17 : a 17 = 1 := by decide

/-- Value of the sequence `a` at 18. -/
@[category test, AMS 11]
theorem a_18 : a 18 = 0 := by decide

/-- Value of the sequence `a` at 19. -/
@[category test, AMS 11]
theorem a_19 : a 19 = 2 := by decide

set_option maxHeartbeats 2000000 in
/--
On Feb. 24, 2009, Zhi-Wei Sun conjectured that $a(n) = 0$ if and only if $n < 16$ or
$n \in \{18, 21, 24, 51, 84, 1011, 59586\}$; in other words, except for
$35, 41, 47, 101, 167, 2021, 119171$, any odd integer greater than $30$ can be written as the
sum of a prime congruent to $1 \bmod 6$, a positive power of $2$ and eleven times a positive
power of $2$.

Disproved at $n = 333811606269876$ by [TheWaler](https://lefttosolve.com/p/OeisA157237.conjecture)
with AI assistance. The proof uses a common product of divisors to rule out all candidate primes.
-/
@[category research solved, AMS 11]
theorem conjecture : ¬ ∀ n : ℕ, 0 < n →
    (a n = 0 ↔ n ≤ 15 ∨ n = 18 ∨ n = 21 ∨ n = 24 ∨ n = 51 ∨ n = 84 ∨ n = 1011 ∨ n = 59586) := by
  -- A product of small factors of the candidate differences.
  let D : ℕ :=
    5 * 7 * 11 * 13 * 17 * 19 * 23 * 29 * 31 * 37 *
    41 * 43 * 47 * 53 * 59 * 61 * 67 * 71 * 73 * 79 *
    83 * 89 * 97 * 101 * 103 * 107 * 109 * 127 * 137 * 139 *
    149 * 151 * 157 * 163 * 167 * 173 * 179 * 191 * 193 * 229 *
    281 * 311 * 353 * 383 * 397 * 419 * 461 * 463 * 467 * 541 *
    547 * 599 * 727 * 787 * 887 * 967 * 1061 * 1291 * 1481 * 1487 *
    1583 * 1597 * 2153 * 2161 * 2393 * 2657 * 3119 * 3253 * 3469 * 4519 *
    4657 * 5209 * 5227 * 5233 * 5717 * 6079 * 6871 * 8093 * 8539 * 24203 *
    25931 * 30493 * 41539 * 53593 * 101173 * 111497 * 124717 * 421699 * 991579 * 1846153 *
    2952689 * 4452533 * 6511469 * 8253541 * 8641541 * 15130439 * 15134681 * 17732999 * 22220267
  have cert : ∀ i : Fin 50, ∀ j : Fin 46, 1 ≤ i.val → 1 ≤ j.val →
      let r := 667623212539751 - (2 ^ i.val + 11 * 2 ^ j.val)
      r % 6 = 1 → 1 < Nat.gcd r D ∧ Nat.gcd r D < r := by
    dsimp only [D]
    decide +kernel
  intro h
  have hz : a 333811606269876 = 0 := by
    unfold a
    rw [ite_eq_right (by decide)]
    apply Finset.sum_eq_zero
    intro x hx
    apply Finset.sum_eq_zero
    intro y hy
    apply ite_eq_right
    rintro ⟨hlt, hp, hr⟩
    change 2 ^ x + 11 * 2 ^ y < 667623212539751 at hlt
    have hx' : x < 50 := by
      by_contra! hge
      have := Nat.pow_le_pow_right (by decide : 0 < 2) hge
      omega
    have hy' : y < 46 := by
      by_contra! hge
      have := Nat.pow_le_pow_right (by decide : 0 < 2) hge
      exact (not_le_of_gt hlt) (le_trans (by decide : 667623212539751 ≤ 11 * 2 ^ 46)
        (le_trans (Nat.mul_le_mul_left 11 this) (Nat.le_add_left _ _)))
    obtain ⟨h₁, h₂⟩ := cert ⟨x, hx'⟩ ⟨y, hy'⟩ (Finset.mem_Icc.mp hx).1
      (Finset.mem_Icc.mp hy).1 hr
    exact (hp.eq_one_or_self_of_dvd _ (Nat.gcd_dvd_left _ D)).elim h₁.ne' h₂.ne
  have := (h 333811606269876 (by decide)).mp hz
  omega

end OeisA157237
