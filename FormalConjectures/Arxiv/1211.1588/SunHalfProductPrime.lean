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
# Sun's conjecture on representations $n = p + q$ with $(p + 1) q / 2 + 1$ prime

Zhi-Wei Sun conjectured that every integer $n > 3$ can be written as $n = p + q$ with $q > 0$
such that $p$ and $\frac{(p + 1) q}{2} + 1$ are both prime (Conjecture 2.17 of his list of
conjectures on representations involving primes). The conjecture has been verified for all
$4 \le n \le 10^8$.

Since $(p + 1) q$ need not be even when $p = 2$, the statement below requires
$\frac{(p + 1) q}{2} + 1$ to be a natural number that is prime, which is expressed by asking
for a prime $r$ with $2 r = (p + 1) q + 2$.

*References:*
- Z.-W. Sun, *Conjectures on representations involving primes*, in: M. Nathanson (ed.),
  Combinatorial and Additive Number Theory II, Springer Proc. Math. Stat. **220**, Springer,
  2017, pp. 279–310.
- [arXiv:1211.1588](https://arxiv.org/abs/1211.1588)
- [OEIS A230254](https://oeis.org/A230254)
-/

@[expose] public section

namespace SunHalfProductPrime

/--
**Sun's Conjecture 2.17.** Every integer $n > 3$ can be written as $n = p + q$ with $q > 0$
such that $p$ is prime and $\frac{(p + 1) q}{2} + 1$ is a (natural number) prime.
-/
@[category research open, AMS 11]
theorem sun_half_product_prime (n : ℕ) (hn : 3 < n) :
    ∃ p q r : ℕ, 0 < q ∧ p + q = n ∧ p.Prime ∧ r.Prime ∧
      2 * r = (p + 1) * q + 2 := by
  sorry

/-- $4 = 3 + 1$: $3$ is prime and $\frac{4 \cdot 1}{2} + 1 = 3$ is prime. -/
@[category test, AMS 11]
theorem sun_half_product_prime_four :
    ∃ p q r : ℕ, 0 < q ∧ p + q = 4 ∧ p.Prime ∧ r.Prime ∧
      2 * r = (p + 1) * q + 2 :=
  ⟨3, 1, 3, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩

/-- $5 = 3 + 2$: $3$ is prime and $\frac{4 \cdot 2}{2} + 1 = 5$ is prime. -/
@[category test, AMS 11]
theorem sun_half_product_prime_five :
    ∃ p q r : ℕ, 0 < q ∧ p + q = 5 ∧ p.Prime ∧ r.Prime ∧
      2 * r = (p + 1) * q + 2 :=
  ⟨3, 2, 5, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩

/-- $6 = 5 + 1$: $5$ is prime and $\frac{6 \cdot 1}{2} + 1 = 4$ is not prime, but
$6 = 3 + 3$ works: $3$ is prime and $\frac{4 \cdot 3}{2} + 1 = 7$ is prime. -/
@[category test, AMS 11]
theorem sun_half_product_prime_six :
    ∃ p q r : ℕ, 0 < q ∧ p + q = 6 ∧ p.Prime ∧ r.Prime ∧
      2 * r = (p + 1) * q + 2 :=
  ⟨3, 3, 7, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩

end SunHalfProductPrime
