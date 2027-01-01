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
# Prime factors of $2^n - 1$ of the form $kn + 1$

A182590: $a(n)$ is the number of distinct prime factors of $2^n - 1$ of the form $kn + 1$
(offset $2$). A46800: the number of distinct prime factors of $2^n - 1$.

T. Ordowski (OEIS, 2017) notes that $a(n) = A46800(n)$ whenever $n$ is prime, since $2$ has
multiplicative order $n$ modulo every prime factor $p$ of $2^n - 1$, so $n \mid p - 1$ (proved
below), and conjectures the converse: if $a(n) = A46800(n)$, then $n$ is prime. Equivalently,
$a(n) < A46800(n)$ for every composite $n$.

*References:*
- [A182590](https://oeis.org/A182590)
- [A46800](https://oeis.org/A046800)
-/

@[expose] public section

namespace OeisA182590

/-- $a(n)$: the number of distinct prime factors $p$ of $2^n - 1$ with $n \mid p - 1$,
i.e. of the form $kn + 1$. -/
def a (n : ℕ) : ℕ := ((2 ^ n - 1).primeFactors.filter (fun p => n ∣ p - 1)).card

/-- A46800: the number of distinct prime factors of $2^n - 1$. -/
def A46800 (n : ℕ) : ℕ := (2 ^ n - 1).primeFactors.card

/-- $2^6 - 1 = 63 = 3^2 \cdot 7$: only $7$ has the form $6k + 1$. -/
@[category test, AMS 11]
theorem a_six : a 6 = 1 ∧ A46800 6 = 2 := by
  have h : (2 ^ 6 - 1 : ℕ).primeFactors = {3, 7} := by
    rw [show (2 ^ 6 - 1 : ℕ) = 3 ^ 2 * 7 by norm_num, Nat.primeFactors_mul (by norm_num) (by norm_num),
      Nat.primeFactors_prime_pow (by norm_num) Nat.prime_three, Nat.Prime.primeFactors (by norm_num)]
    rfl
  refine ⟨?_, ?_⟩
  · rw [a, h]; decide
  · rw [A46800, h]; decide

/-- $2^{11} - 1 = 2047 = 23 \cdot 89$, and both factors are $\equiv 1 \pmod{11}$. -/
@[category test, AMS 11]
theorem a_eleven : a 11 = 2 ∧ A46800 11 = 2 := by
  have h : (2 ^ 11 - 1 : ℕ).primeFactors = {23, 89} := by
    rw [show (2 ^ 11 - 1 : ℕ) = 23 * 89 by norm_num, Nat.primeFactors_mul (by norm_num) (by norm_num),
      Nat.Prime.primeFactors (by norm_num), Nat.Prime.primeFactors (by norm_num)]
    rfl
  refine ⟨?_, ?_⟩
  · rw [a, h]; decide
  · rw [A46800, h]; decide

/-- The offset matters: $2^1 - 1 = 1$ has no prime factors, so $a(1) = A46800(1) = 0$, but $1$ is
not prime. -/
@[category test, AMS 11]
theorem a_one : a 1 = A46800 1 ∧ ¬ (1 : ℕ).Prime := by
  refine ⟨?_, Nat.not_prime_one⟩
  simp [a, A46800]

/-- If $n$ is prime, every prime factor $p$ of $2^n - 1$ satisfies $p \equiv 1 \pmod n$: the order
of $2$ modulo $p$ divides the prime $n$ and is not $1$, so it is $n$, and it divides $p - 1$.
This is a classical consequence of Fermat's little theorem. -/
@[category textbook, AMS 11]
theorem a_eq_of_prime {n : ℕ} (hn : n.Prime) : a n = A46800 n := by
  unfold a A46800
  congr 1
  apply Finset.filter_true_of_mem
  intro p hp
  have hpp : p.Prime := Nat.prime_of_mem_primeFactors hp
  have hdvd : p ∣ 2 ^ n - 1 := Nat.dvd_of_mem_primeFactors hp
  have := Fact.mk hpp
  have h1 : (2 : ZMod p) ^ n = 1 := by
    have h : ((2 ^ n - 1 : ℕ) : ZMod p) = 0 := (ZMod.natCast_eq_zero_iff _ _).2 hdvd
    rw [Nat.cast_sub Nat.one_le_two_pow] at h
    push_cast at h
    exact sub_eq_zero.1 h
  have h2 : (2 : ZMod p) ≠ 0 := by
    intro h0
    rw [h0, zero_pow hn.ne_zero] at h1
    exact zero_ne_one h1
  have hord : orderOf (2 : ZMod p) = n := by
    rcases (Nat.dvd_prime hn).1 (orderOf_dvd_of_pow_eq_one h1) with h | h
    · exfalso
      rw [orderOf_eq_one_iff] at h
      have h3 : ((1 : ℕ) : ZMod p) = 0 := by
        rw [show ((1 : ℕ) : ZMod p) = 2 - 1 by norm_num, h, sub_self]
      exact hpp.not_dvd_one ((ZMod.natCast_eq_zero_iff _ _).1 h3)
    · exact h
  rw [← hord]
  exact ZMod.orderOf_dvd_card_sub_one h2

/-- **Ordowski's conjecture** (OEIS A182590): if every prime factor of $2^n - 1$ has the form
$kn + 1$, then $n$ is prime. -/
@[category research open, AMS 11]
theorem conjecture : ∀ n : ℕ, 2 ≤ n → a n = A46800 n → n.Prime := by
  sorry

/-- The equivalent form asked in the OEIS entry: is $a(n) < A46800(n)$ for every composite $n$? -/
@[category research open, question, AMS 11]
theorem conjecture_lt : ∀ n : ℕ, 2 ≤ n → ¬ n.Prime → a n < A46800 n := by
  sorry

/-- The two forms are equivalent, since $a(n) \le A46800(n)$ always. -/
@[category test, AMS 11]
theorem conjecture_iff_conjecture_lt :
    (∀ n : ℕ, 2 ≤ n → a n = A46800 n → n.Prime) ↔
      (∀ n : ℕ, 2 ≤ n → ¬ n.Prime → a n < A46800 n) := by
  have hle : ∀ n, a n ≤ A46800 n := fun n => Finset.card_filter_le _ _
  refine ⟨fun h n hn hnp => lt_of_le_of_ne (hle n) fun he => hnp (h n hn he),
    fun h n hn he => by_contra fun hnp => (h n hn hnp).ne he⟩

end OeisA182590
