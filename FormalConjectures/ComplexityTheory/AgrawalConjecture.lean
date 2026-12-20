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
# Agrawal's Primality Conjecture

This file contains the formalization of Agrawal's conjecture from the AKS primality test.

*References:*
- [Wikipedia: Agrawal–Kayal–Saxena primality test](https://en.wikipedia.org/wiki/Agrawal%E2%80%93Kayal%E2%80%93Saxena_primality_test#Agrawal_conjecture)

## The Conjecture (Agrawal, 2004)

Let p and q be primes with q > p. If the number
$$\frac{p^q - 1}{p - 1} = 1 + p + p^2 + \dots + p^{q-1}$$
is prime, then p must be of the form $q^k + 1$ for some integer k ≥ 1.

The "if" direction is a known theorem: if p = q^k + 1 with q prime and k ≥ 1,
then (p^q - 1)/(p-1) is indeed prime. Thus the conjecture concerns only the converse.

This is an open problem in computational number theory.
-/

public section

namespace AgrawalConjecture

/-!
/-- Agrawal's Conjecture Statement

The conjecture states that if p and q are primes with q > p, and (p^q - 1)/(p-1) is prime,
then p must be of the form q^k + 1 for some k ≥ 1.

This is an open problem in computational number theory.
-/
@[research open category := ComplexityTheory.AgrawalConjecture.AMS 11 08] public theorem agrawal_conjecture (p q : ℕ) (hp : Nat.Prime p) (hq : Nat.Prime q)
    (hqp : q > p) (hprime : Nat.Prime ((p^q - 1) / (p - 1))) :
    ∃ k : ℕ, k ≥ 1 ∧ p = q^k + 1 := by sorry

end AgrawalConjecture
