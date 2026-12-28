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
# Diffie--Hellman safe primes with generator 2

A safe prime is a prime $p$ with $(p-1)/2$ prime. Finite-field Diffie--Hellman groups in TLS use
safe primes, and the generator $2$ is common. If $p \equiv 7 \pmod 8$ then $2$ is a square and
generates the subgroup of prime order $(p-1)/2$. If $p \equiv 3 \pmod 8$ then $2$ is a primitive
root. [Dickson's conjecture](https://en.wikipedia.org/wiki/Dickson%27s_conjecture) implies that
both kinds of safe prime are infinite: the two statements are its special cases for the pairs
$(4n+3, 8n+7)$ and $(4n+1, 8n+3)$. Whenever both members of a pair are prime, the second
member $p$ is a safe prime, with $p \equiv 7 \pmod 8$ in the first pair and
$p \equiv 3 \pmod 8$ in the second. Neither infinitude is known.

*References:*
- [RFC 7919: Negotiated Finite Field Diffie-Hellman Ephemeral Parameters for TLS](https://www.rfc-editor.org/rfc/rfc7919)
- [Wikipedia: Safe and Sophie Germain primes](https://en.wikipedia.org/wiki/Safe_and_Sophie_Germain_primes)
-/

@[expose] public section

namespace SafePrimeGenerator

/--
There are infinitely many safe primes $p$ such that $2$ generates the subgroup of prime order
$(p-1)/2$ of $(\mathbb{Z}/p\mathbb{Z})^\times$.
-/
@[category research open, AMS 11]
theorem infinite_safe_primes_two_generates_subgroup :
    {p : ℕ | p.Prime ∧ ((p - 1) / 2).Prime ∧ orderOf (2 : ZMod p) = (p - 1) / 2}.Infinite := by
  sorry

/--
There are infinitely many safe primes $p$ such that $2$ is a primitive root modulo $p$.
-/
@[category research open, AMS 11]
theorem infinite_safe_primes_two_primitive_root :
    {p : ℕ | p.Prime ∧ ((p - 1) / 2).Prime ∧ orderOf (2 : ZMod p) = p - 1}.Infinite := by
  sorry

end SafePrimeGenerator
