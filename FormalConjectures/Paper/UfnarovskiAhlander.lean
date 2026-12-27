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
# Ufnarovski–Åhlander conjectures on the arithmetic derivative

*References:*

* [U. Ufnarovski, B. Åhlander, How to differentiate a number, J. Integer Seq. 6 (2003), Article 03.3.4](https://cs.uwaterloo.ca/journals/JIS/VOL6/Ufnarovski/ufnarovski.html)
* [J. Kovič, The Arithmetic Derivative and Antiderivative, J. Integer Seq. 15 (2012), Article 12.3.8](https://cs.uwaterloo.ca/journals/JIS/VOL15/Kovic/kovic4.pdf)
* [B. Emmons, X. Xiao, The Arithmetic Partial Derivative, arXiv:2201.12453](https://arxiv.org/abs/2201.12453)

The arithmetic derivative of $n$ is $D(n) = \sum_{p \mid n} v_p(n) \cdot n / p$.
Conjecture 1 of Ufnarovski–Åhlander (infinitely many composites reach 0) is `conjecture1_ufnarovski`.
Conjecture 2 of Ufnarovski–Åhlander says that for every $n \ge 1$ either some iterate $D^k(n)$
is $0$, or the iterates tend to $\infty$, or $n = p^p$ for a prime $p$. This is false: for
$n = 1647082 = 2 \cdot 823541$ we have $D(n) = 2 + 823541 = 823543 = 7^7$, and $7^7$ is a
fixed point of $D$. Emmons and Xiao note that the conjecture is not correct as stated and give a
modified version, their Conjecture 1, which is formalized as `conjecture1_modified` below.
-/

@[expose] public section

namespace UfnarovskiAhlander

open Finset Filter

/-- The arithmetic derivative: $D(n) = \sum_{p \in \mathrm{primeFactors}(n)} v_p(n) \cdot (n / p)$. -/
def arithDeriv (n : ℕ) : ℕ := ∑ p ∈ n.primeFactors, n.factorization p * (n / p)

/-- For distinct primes $a$, $b$, the arithmetic derivative of $a b$ is $a + b$. -/
@[category API, AMS 11]
lemma arithDeriv_mul_primes {a b : ℕ} (ha : a.Prime) (hb : b.Prime) (hab : a ≠ b) :
    arithDeriv (a * b) = a + b := by
  have nba : ¬ b ∣ a := fun h => hab ((Nat.prime_dvd_prime_iff_eq hb ha).1 h).symm
  have nab : ¬ a ∣ b := fun h => hab ((Nat.prime_dvd_prime_iff_eq ha hb).1 h)
  have hpf : (a * b).primeFactors = {a, b} := by
    rw [Nat.primeFactors_mul ha.ne_zero hb.ne_zero, ha.primeFactors, hb.primeFactors]
    exact (Finset.insert_eq a {b}).symm
  have fa : (a * b).factorization a = 1 := by
    rw [Nat.factorization_mul ha.ne_zero hb.ne_zero, Finsupp.add_apply, ha.factorization_self,
      Nat.factorization_eq_zero_of_not_dvd nab]
  have fb : (a * b).factorization b = 1 := by
    rw [Nat.factorization_mul ha.ne_zero hb.ne_zero, Finsupp.add_apply, hb.factorization_self,
      Nat.factorization_eq_zero_of_not_dvd nba]
  unfold arithDeriv
  rw [hpf, Finset.sum_pair hab, fa, fb, one_mul, one_mul,
    Nat.mul_div_cancel_left b ha.pos, Nat.mul_div_cancel a hb.pos]
  omega

/-- Conjecture 2 of Ufnarovski–Åhlander as stated: every $n \ge 1$ has an iterate of $D$ equal to
$0$, or the iterates of $D$ tend to $\infty$, or $n = p^p$ for a prime $p$. This is false. -/
@[category research solved, AMS 11]
theorem conjecture2_false :
    ¬ ∀ n : ℕ, 1 ≤ n →
      ((∃ k, arithDeriv^[k] n = 0) ∨
        Tendsto (fun k => arithDeriv^[k] n) atTop atTop ∨
        ∃ p, p.Prime ∧ n = p ^ p) := by
  intro H
  have h7 : Nat.Prime 7 := by norm_num
  have hfix : arithDeriv (7 ^ 7) = 7 ^ 7 := by
    unfold arithDeriv
    rw [Nat.primeFactors_prime_pow (by norm_num) h7, Finset.sum_singleton, Nat.factorization_pow,
      Finsupp.smul_apply, h7.factorization_self, smul_eq_mul, mul_one]
    norm_num
  have h1 : arithDeriv 1647082 = 7 ^ 7 := by
    rw [show (1647082 : ℕ) = 2 * 823541 by norm_num,
      arithDeriv_mul_primes Nat.prime_two (by norm_num : Nat.Prime 823541) (by norm_num)]
    norm_num
  have horbit : ∀ k, arithDeriv^[k + 1] 1647082 = 7 ^ 7 := fun k => by
    rw [Function.iterate_succ_apply, h1]
    exact Function.iterate_fixed hfix k
  rcases H 1647082 (by norm_num) with ⟨k, hk⟩ | hT | ⟨p, hp, hpp⟩
  · cases k with
    | zero => norm_num at hk
    | succ j => rw [horbit j] at hk; norm_num at hk
  · obtain ⟨k, hk1, hk2⟩ := ((tendsto_atTop.1 hT (7 ^ 7 + 1)).and (eventually_ge_atTop 1)).exists
    obtain ⟨j, rfl⟩ : ∃ j, k = j + 1 := ⟨k - 1, by omega⟩
    simp only [horbit] at hk1
    norm_num at hk1
  · have h2 : (1647082 : ℕ).primeFactors = {2, 823541} := by
      rw [show (1647082 : ℕ) = 2 * 823541 by norm_num,
        Nat.primeFactors_mul (by norm_num) (by norm_num), Nat.prime_two.primeFactors,
        (by norm_num : Nat.Prime 823541).primeFactors]
      rfl
    have hc := congrArg Finset.card (congrArg Nat.primeFactors hpp)
    rw [h2, Nat.primeFactors_pow _ hp.ne_zero, hp.primeFactors, Finset.card_pair (by norm_num)] at hc
    simp at hc


/-- Emmons–Xiao's modified Conjecture 1 (arXiv:2201.12453), for the arithmetic derivative $D$:
for every $n \ge 1$, exactly one of the following holds. Either $D^k(n) = 0$, or $D^k(n) = p^p$
for some prime $p$, for all sufficiently large $k$; or $D^k(n) \to \infty$. -/
@[category research open, AMS 11]
theorem conjecture1_modified :
    ∀ n : ℕ, 1 ≤ n →
      let A := ∀ᶠ k in atTop, arithDeriv^[k] n = 0 ∨ ∃ p : ℕ, p.Prime ∧ arithDeriv^[k] n = p ^ p
      let B := Tendsto (fun k => arithDeriv^[k] n) atTop atTop
      (A ∧ ¬ B) ∨ (¬ A ∧ B) := by
  sorry

/-! ## Conjecture 1 (Ufnarovski–Åhlander 2003), same arithmetic derivative -/

/-- Conjecture 1 (Ufnarovski–Åhlander 2003): infinitely many composite $n$ have some iterate
of the arithmetic derivative equal to $0$. -/
@[category research open, AMS 11]
theorem conjecture1_ufnarovski :
    {n : ℕ | 1 < n ∧ ¬ n.Prime ∧ ∃ k, arithDeriv^[k] n = 0}.Infinite := by
  sorry

/-- Sanity check: $0$ is absorbing, so $0^{(k)} = 0$ for all $k$. -/
@[category test, AMS 11]
theorem arithDeriv_iterate_zero (k : ℕ) : arithDeriv^[k] 0 = 0 :=
  Function.iterate_fixed (by simp [arithDeriv]) k

end UfnarovskiAhlander
