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
# MathOverflow 303141: The smallest prime exponent in a coprime solution of $A + B = C$

Let $A$, $B$ and $C$ be positive integers with $A + B = C$ and $\gcd(A, B, C) = 1$. Let $d$ be the
smallest exponent appearing in the prime factorizations of $A$, $B$ and $C$. The question asks
whether $d \le 5$ always holds. The asker reported that $d \le 3$ in every case examined.

If $d \ge 6$, then $\operatorname{rad}(ABC) \le (ABC)^{1/6} \le C^{1/2}$. So the $abc$ conjecture
implies that only finitely many such triples have $d \ge 6$. A comment records that no triple with
$d \ge 4$ was found up to $10^{16}$, and a March 2026 comment says the case $d \ge 3$ was checked up
to $2^{63}$.

If one of $A$, $B$ and $C$ equals $1$, it has no prime factors and contributes no exponent to $d$.

*References:*
- [MathOverflow 303141](https://mathoverflow.net/questions/303141).
-/

@[expose] public section

namespace Mathoverflow303141

/-- The exponents appearing in the prime factorization of $n$. This is empty when $n = 1$. -/
def primeExponents (n : ℕ) : Finset ℕ :=
  n.primeFactors.image fun p ↦ n.factorization p

/-- $1 + 2^3 = 3^2$ has smallest exponent $2$. -/
@[category test, AMS 11]
theorem primeExponents_example :
    primeExponents 1 ∪ primeExponents (2 ^ 3) ∪ primeExponents (3 ^ 2) = {2, 3} := by
  have h2 : (2 ^ 3).primeFactors = {2} :=
    Nat.primeFactors_prime_pow (by norm_num) Nat.prime_two
  have h3 : (3 ^ 2).primeFactors = {3} :=
    Nat.primeFactors_prime_pow (by norm_num) Nat.prime_three
  have hf2 : (2 ^ 3).factorization 2 = 3 := by
    rw [Nat.Prime.factorization_pow Nat.prime_two]; simp
  have hf3 : (3 ^ 2).factorization 3 = 2 := by
    rw [Nat.Prime.factorization_pow Nat.prime_three]; simp
  simp only [primeExponents, Nat.primeFactors_one, Finset.image_empty, Finset.empty_union, h2, h3,
    Finset.image_singleton, hf2, hf3]
  decide

/--
Let $A$, $B$ and $C$ be positive integers with $A + B = C$ and $\gcd(A, B, C) = 1$. Is the smallest
exponent appearing in the prime factorizations of $A$, $B$ and $C$ always at most $5$?
-/
@[category research open, question, AMS 11]
theorem mathoverflow_303141 :
    ∀ A B C : ℕ, 0 < A → 0 < B → A + B = C → Nat.gcd A (Nat.gcd B C) = 1 →
      ∃ e ∈ primeExponents A ∪ primeExponents B ∪ primeExponents C, e ≤ 5 := by
  sorry

end Mathoverflow303141
