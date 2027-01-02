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
# Perfect totient numbers

A **perfect totient number** is a positive integer $n$ that equals the sum of its iterated
totients: writing $\varphi^1(n) = \varphi(n)$ and $\varphi^{i+1}(n) = \varphi(\varphi^i(n))$,
$$
n = \varphi(n) + \varphi^2(n) + \varphi^3(n) + \cdots + 1,
$$
where the iteration stops at $1$. For example, $9 = 6 + 2 + 1$ and
$327 = 216 + 72 + 24 + 8 + 4 + 2 + 1$. The first perfect totient numbers are
$3, 9, 15, 27, 39, 81, 111, 183, 243, 255, 327, 363, 471, 729, \dots$ (`OEIS A082897`).

Every power of $3$ is a perfect totient number, and if $p = 4 \cdot 3^k + 1$ is prime then $3p$
is a perfect totient number (Venkataraman, 1975). If $p > 3$ is prime and $3p$ is a perfect totient
number, then $p \equiv 1 \pmod 4$ (Mohan and Suryanarayana, 1982). It is **not known** whether
there is any perfect totient number of the form $3^k p$ with $p$ prime and $k > 3$
(Wikipedia; Guy, *Unsolved Problems in Number Theory*, §B41).

*References:*
- [Wikipedia, Perfect totient number](https://en.wikipedia.org/wiki/Perfect_totient_number)
- [OEIS A082897](https://oeis.org/A082897)
- R. K. Guy, *Unsolved Problems in Number Theory*, 3rd ed., Springer (2004), §B41.
- D. E. Iannucci, M. Deng and G. L. Cohen, *On perfect totient numbers*, J. Integer Seq. **6**
  (2003), Article 03.4.5.
- T. Venkataraman, *Perfect totient number*, The Mathematics Student **43** (1975), 178.
-/

@[expose] public section

namespace PerfectTotientNumber

/--
Auxiliary function: `iteratedTotientSumAux k n` adds up `φ(n) + φ²(n) + ⋯ + 1` using at most `k`
iterations of `φ`.
-/
def iteratedTotientSumAux : ℕ → ℕ → ℕ
  | 0, _ => 0
  | k + 1, n => if n ≤ 1 then 0 else n.totient + iteratedTotientSumAux k n.totient

/--
The sum of the iterated totients of $n$, $\varphi(n) + \varphi^2(n) + \cdots + 1$, stopping at
$1$. For $n \le 1$ the sum is $0$. Since $\varphi(m) < m$ for $m > 1$, at most $n$ iterations
are needed.
-/
def iteratedTotientSum (n : ℕ) : ℕ :=
  iteratedTotientSumAux n n

/--
A *perfect totient number* is an integer $n > 1$ equal to the sum of its iterated totients.
-/
def IsPerfectTotient (n : ℕ) : Prop :=
  1 < n ∧ iteratedTotientSum n = n

instance (n : ℕ) : Decidable (IsPerfectTotient n) :=
  inferInstanceAs (Decidable (1 < n ∧ iteratedTotientSum n = n))

/--
**Perfect totient numbers of the form $3^k p$** (Wikipedia; Guy §B41). Is there a perfect totient
number of the form $3^k p$ where $p$ is prime and $k > 3$?

The prime $p$ is required to be different from $3$, since otherwise $3^k p = 3^{k+1}$ is a power of
$3$, and every power of $3$ is a perfect totient number.
-/
@[category research open, question, AMS 11]
theorem perfect_totient_three_pow_mul_prime :
    ∃ k p : ℕ, 3 < k ∧ p.Prime ∧ p ≠ 3 ∧ IsPerfectTotient (3 ^ k * p) := by
  sorry

/-- The iterated totient sum of $9$ is $6 + 2 + 1 = 9$. -/
@[category test, AMS 11]
theorem iteratedTotientSum_nine : iteratedTotientSum 9 = 9 := by
  decide +kernel

/-- $9$ is a perfect totient number. -/
@[category test, AMS 11]
theorem isPerfectTotient_nine : IsPerfectTotient 9 := by
  decide +kernel

/-- $15 = 8 + 4 + 2 + 1$ and $327 = 216 + 72 + 24 + 8 + 4 + 2 + 1$ are perfect totient numbers. -/
@[category test, AMS 11]
theorem isPerfectTotient_fifteen_and_327 : IsPerfectTotient 15 ∧ IsPerfectTotient 327 := by
  decide +kernel

/-- The first perfect totient numbers are $3, 9, 15, 27, 39, 81$. -/
@[category test, AMS 11]
theorem isPerfectTotient_le_81 (n : ℕ) (hn : n ≤ 81) :
    IsPerfectTotient n ↔ n = 3 ∨ n = 9 ∨ n = 15 ∨ n = 27 ∨ n = 39 ∨ n = 81 := by
  revert n
  decide +kernel

/-- $4375$ is a perfect totient number not divisible by $3$. -/
@[category test, AMS 11]
theorem isPerfectTotient_4375 : IsPerfectTotient 4375 ∧ ¬ 3 ∣ 4375 := by
  decide +kernel

/-- $51 = 3 \cdot 17$ is not a perfect totient number. -/
@[category test, AMS 11]
theorem not_isPerfectTotient_fiftyone : ¬ IsPerfectTotient 51 := by
  decide +kernel

/-- One unfolding step of the iterated totient sum, for `2 ≤ n`. -/
@[category test, AMS 11]
theorem iteratedTotientSumAux_succ (k : ℕ) {n : ℕ} (hn : 2 ≤ n) :
    iteratedTotientSumAux (k + 1) n = n.totient + iteratedTotientSumAux k n.totient := by
  simp [iteratedTotientSumAux, show ¬ n ≤ 1 by omega]

/-- One unfolding step of the iterated totient sum, for `n ≤ 1`. -/
@[category test, AMS 11]
theorem iteratedTotientSumAux_succ_of_le_one (k : ℕ) {n : ℕ} (hn : n ≤ 1) :
    iteratedTotientSumAux (k + 1) n = 0 := by
  simp [iteratedTotientSumAux, hn]

/-- The auxiliary sum stabilises once the fuel is at least `n`. -/
@[category test, AMS 11]
theorem iteratedTotientSumAux_eq (n : ℕ) : ∀ k : ℕ, n ≤ k →
    iteratedTotientSumAux k n = iteratedTotientSumAux n n := by
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    intro k hk
    obtain _ | k := k
    · obtain rfl : n = 0 := by omega
      rfl
    obtain _ | n := n
    · rfl
    by_cases h1 : n = 0
    · subst h1
      rw [iteratedTotientSumAux_succ_of_le_one, iteratedTotientSumAux_succ_of_le_one] <;> omega
    · have h2 : 2 ≤ n + 1 := by omega
      rw [iteratedTotientSumAux_succ k h2, iteratedTotientSumAux_succ n h2]
      have hlt : (n + 1).totient < n + 1 := Nat.totient_lt _ (by omega)
      rw [ih _ hlt k (by omega)]
      congr 1
      exact (ih _ hlt n (Nat.le_of_lt_succ hlt)).symm

/-- Unfolding lemma: for `2 ≤ n`, the iterated totient sum of `n` is `φ(n)` plus the iterated
totient sum of `φ(n)`. -/
@[category test, AMS 11]
theorem iteratedTotientSum_eq {n : ℕ} (hn : 2 ≤ n) :
    iteratedTotientSum n = n.totient + iteratedTotientSum n.totient := by
  obtain _ | m := n
  · omega
  have e2 := iteratedTotientSumAux_succ m hn
  unfold iteratedTotientSum
  rw [e2]
  congr 1
  by_cases h1 : (m + 1).totient ≤ 1
  · have : (m + 1).totient = 1 := by
      have := Nat.totient_pos.2 (show 0 < m + 1 by omega)
      omega
    rw [this]
    obtain _ | j := m
    · rfl
    · exact iteratedTotientSumAux_succ_of_le_one j le_rfl
  · have hlt : (m + 1).totient < m + 1 := Nat.totient_lt _ (by omega)
    have hle : (m + 1).totient ≤ m := by omega
    exact iteratedTotientSumAux_eq _ _ hle

/-- For $n \ge 2$, the iterated totient sum of $n$ is odd. -/
@[category test, AMS 11]
theorem odd_iteratedTotientSum : ∀ n : ℕ, 2 ≤ n → Odd (iteratedTotientSum n) := by
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    intro hn
    rw [iteratedTotientSum_eq hn]
    by_cases h2 : n = 2
    · subst h2
      decide +kernel
    · have h3 : 3 ≤ n := by omega
      have heven : Even n.totient := Nat.totient_even h3
      have hlt : n.totient < n := Nat.totient_lt n (by omega)
      have hpos : 0 < n.totient := Nat.totient_pos.2 (by omega)
      by_cases h1 : n.totient = 1
      · rw [h1] at heven ⊢
        rw [show iteratedTotientSum 1 = 0 by rfl, add_zero]
        exact absurd heven (by decide)
      · exact heven.add_odd (ih _ hlt (by omega))

/-- Every perfect totient number is odd. -/
@[category test, AMS 11]
theorem odd_of_isPerfectTotient {n : ℕ} (h : IsPerfectTotient n) : Odd n := by
  have := odd_iteratedTotientSum n h.1
  rwa [h.2] at this

end PerfectTotientNumber
