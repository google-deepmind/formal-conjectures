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
# $3$ is a primitive root modulo primes of the form $16 q^4 + 1$

*Reference:*
* [Open Problem Garden](http://www.openproblemgarden.org/op/primes_p_such_that_3_is_a_primitive_root_modulo_p)

Let $q > 3$ be a prime such that $p = 16 q^4 + 1$ is also prime. The conjecture states that $3$
is a primitive root modulo $p$, that is, the multiplicative order of $3$ modulo $p$ is $p - 1$.

Since $p - 1 = 2^4 q^4$, the order of $3$ is $p - 1$ exactly when $3$ is neither a quadratic
residue nor a $q$-th power residue modulo $p$. By quadratic reciprocity $3$ is never a quadratic
residue modulo $p$ (`three_not_isSquare`), so the conjecture is equivalent to
$3^{16 q^3} \not\equiv 1 \pmod p$. This reduction is sketched in a comment on the Open Problem
Garden page, which gives no bibliography for the conjecture.
-/

@[expose] public section

namespace ThreePrimitiveRoot

/--
**Conjecture.** If $q > 3$ is prime and $p = 16 q^4 + 1$ is prime, then $3$ is a primitive root
modulo $p$.
-/
@[category research open, AMS 11]
theorem three_primitive_root (p q : ℕ) (hq : q.Prime) (hq3 : 3 < q) (hp : p.Prime)
    (hpq : p = 16 * q ^ 4 + 1) : orderOf (3 : ZMod p) = p - 1 := by
  sorry

/--
**Equivalent form.** If $q > 3$ is prime and $p = 16 q^4 + 1$ is prime, then $3$ is not a $q$-th
power residue modulo $p$, that is, $3^{16 q^3} \not\equiv 1 \pmod p$.
-/
@[category research open, AMS 11]
theorem three_primitive_root.variants.not_qth_power_residue (p q : ℕ) (hq : q.Prime)
    (hq3 : 3 < q) (hp : p.Prime) (hpq : p = 16 * q ^ 4 + 1) :
    (3 : ZMod p) ^ (16 * q ^ 3) ≠ 1 := by
  sorry

/--
If $q > 3$ is prime and $p = 16 q^4 + 1$ is prime, then $3$ is a quadratic non-residue modulo
$p$. Indeed $p \equiv 1 \pmod 4$ and $p \equiv 2 \pmod 3$, so by quadratic reciprocity
$\left(\frac{3}{p}\right) = \left(\frac{p}{3}\right) = -1$.
-/
@[category textbook, AMS 11]
theorem three_not_isSquare (p q : ℕ) (hq : q.Prime) (hq3 : 3 < q) (hp : p.Prime)
    (hpq : p = 16 * q ^ 4 + 1) : ¬ IsSquare (3 : ZMod p) := by
  have := Fact.mk hp
  have h4 : p % 4 = 1 := by
    rw [hpq]
    generalize q ^ 4 = m
    omega
  have hq3' : q % 3 = 1 ∨ q % 3 = 2 := by
    have : ¬ 3 ∣ q := fun h => by
      have := (Nat.prime_dvd_prime_iff_eq Nat.prime_three hq).1 h
      omega
    omega
  have h3 : p % 3 = 2 := by
    have hm : q ^ 4 % 3 = 1 := by
      rw [Nat.pow_mod]
      rcases hq3' with h | h <;> rw [h]
    rw [hpq]
    generalize q ^ 4 = m at hm ⊢
    omega
  have key := ZMod.exists_sq_eq_prime_iff_of_mod_four_eq_one (p := p) (q := 3) h4 (by norm_num)
  rw [show (3 : ZMod p) = ((3 : ℕ) : ZMod p) by norm_num, key, ← ZMod.natCast_mod p 3, h3]
  unfold IsSquare
  decide

/-- The hypotheses can be met: $q = 17$ is prime and $16 \cdot 17^4 + 1 = 1336337$ is prime. -/
@[category test, AMS 11]
theorem prime_sixteen_mul_seventeen_pow_four_add_one : (16 * 17 ^ 4 + 1).Prime := by
  norm_num

end ThreePrimitiveRoot
