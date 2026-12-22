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
# Generalized Fermat primes

For a base $b > 1$, the *generalized Fermat numbers* in base $b$ are the numbers
$$F_n(b) = b^{2^n} + 1, \qquad n \ge 0.$$
For $b = 2$ these are the ordinary Fermat numbers. A prime of this form is called a
*generalized Fermat prime*. If $b$ is odd then $b^{2^n} + 1$ is even and greater than $2$, hence
composite, so only even bases can give generalized Fermat primes. For instance, in base $10$ the
numbers $11$ and $101$ are prime, while $10001 = 73 \cdot 137$ is composite.

By analogy with the Fermat numbers, it is conjectured that for every fixed base $b$ only finitely
many of the numbers $b^{2^n} + 1$ are prime.

*References:*
- [Wikipedia, Fermat number: Generalized Fermat numbers](https://en.wikipedia.org/wiki/Fermat_number#Generalized_Fermat_numbers)
- [The Prime Pages, Generalized Fermat prime](https://t5k.org/glossary/page.php?sort=GeneralizedFermatPrime)
- [OEIS A080176](https://oeis.org/A080176)
- A. Björn and H. Riesel, *Factors of generalized Fermat numbers*, Math. Comp. 67 (1998), 441–446.
-/

@[expose] public section

namespace GeneralizedFermatPrime

/-- The *generalized Fermat number* $F_n(b) = b^{2^n} + 1$. -/
def genFermat (b n : ℕ) : ℕ := b ^ 2 ^ n + 1

/--
**Generalized Fermat prime conjecture.** For every fixed even base $b > 1$, are only finitely many
of the generalized Fermat numbers $b^{2^n} + 1$ prime?
-/
@[category research open, AMS 11]
theorem finite_generalized_fermat_primes (b : ℕ) (hb : 1 < b) (heven : Even b) :
    {n : ℕ | (genFermat b n).Prime}.Finite := by
  sorry

/-- $F_n(2)$ is the ordinary Fermat number $2^{2^n} + 1$. -/
@[category test, AMS 11]
theorem genFermat_two (n : ℕ) : genFermat 2 n = Nat.fermatNumber n := rfl

/-- $F_0(10) = 11$. -/
@[category test, AMS 11]
theorem genFermat_ten_zero : genFermat 10 0 = 11 := by norm_num [genFermat]

/-- $F_2(10) = 10001$. -/
@[category test, AMS 11]
theorem genFermat_ten_two : genFermat 10 2 = 10001 := by norm_num [genFermat]

/-- $11 = F_0(10)$ is a generalized Fermat prime. -/
@[category test, AMS 11]
theorem prime_genFermat_ten_zero : (genFermat 10 0).Prime := by
  rw [genFermat_ten_zero]; norm_num

/-- $101 = F_1(10)$ is a generalized Fermat prime. -/
@[category test, AMS 11]
theorem prime_genFermat_ten_one : (genFermat 10 1).Prime := by
  norm_num [genFermat]

/-- $10001 = F_2(10) = 73 \cdot 137$ is composite. -/
@[category test, AMS 11]
theorem not_prime_genFermat_ten_two : ¬ (genFermat 10 2).Prime := by
  rw [genFermat_ten_two]
  norm_num

/-- $65537 = F_4(2)$ is a Fermat prime. -/
@[category test, AMS 11]
theorem prime_genFermat_two_four : (genFermat 2 4).Prime := by
  norm_num [genFermat]

/-- $F_5(2) = 4294967297 = 641 \cdot 6700417$ is composite. -/
@[category test, AMS 11]
theorem not_prime_genFermat_two_five : ¬ (genFermat 2 5).Prime := by
  have h : genFermat 2 5 = 641 * 6700417 := by norm_num [genFermat]
  rw [h]
  exact Nat.not_prime_mul (by norm_num) (by norm_num)

/-- For an odd base $b$, every generalized Fermat number $b^{2^n} + 1$ is even. -/
@[category API, AMS 11]
theorem even_genFermat_of_odd {b : ℕ} (hb : Odd b) (n : ℕ) : Even (genFermat b n) :=
  (hb.pow).add_one

/-- For an odd base $b > 1$, no generalized Fermat number $b^{2^n} + 1$ is prime. -/
@[category API, AMS 11]
theorem not_prime_genFermat_of_odd {b : ℕ} (hb : Odd b) (hb1 : 1 < b) (n : ℕ) :
    ¬ (genFermat b n).Prime := by
  intro hp
  have heven := even_genFermat_of_odd hb n
  have h2 : genFermat b n = 2 := hp.even_iff.mp heven
  have hlt : 2 < genFermat b n := by
    have : 1 < b ^ 2 ^ n := Nat.one_lt_pow (by positivity) hb1
    unfold genFermat
    omega
  omega

/-- For an odd base $b > 1$, there are no generalized Fermat primes in base $b$; in particular the
finiteness statement holds for odd bases. -/
@[category API, AMS 11]
theorem finite_generalized_fermat_primes_of_odd (b : ℕ) (hb : Odd b) (hb1 : 1 < b) :
    {n : ℕ | (genFermat b n).Prime}.Finite := by
  have : {n : ℕ | (genFermat b n).Prime} = ∅ := by
    ext n
    simp [not_prime_genFermat_of_odd hb hb1 n]
  rw [this]
  exact Set.finite_empty

end GeneralizedFermatPrime
