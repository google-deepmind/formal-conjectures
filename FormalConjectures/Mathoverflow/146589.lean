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
# Mathoverflow 146589: $n\varphi(n)\equiv 2\pmod{\sigma(n)}$ as a primality test

Let $\varphi$ be Euler's totient function and $\sigma$ the sum-of-divisors function.
Subbarao proved that $n > 22$ is prime if and only if
$n\sigma(n) \equiv 2 \pmod{\varphi(n)}$.

Is $n > 9$ a prime whenever $n\varphi(n) \equiv 2 \pmod{\sigma(n)}$?

The congruence holds for $n = 8$ and $n = 9$, and every prime satisfies it.
The only composite prime powers satisfying it are $8$ and $9$. Dujella and Luca (2012) proved
that for any finite set of primes there are only finitely many solutions whose prime factors lie
in that set, and determined all solutions of the form $2^a 3^b$.

*References:*
- [mathoverflow/146589](https://mathoverflow.net/questions/146589).
- A. Dujella and F. Luca, *On a variation of a congruence of Subbarao*,
  J. Aust. Math. Soc. 93 (2012), 85--90.
-/

@[expose] public section

namespace Mathoverflow146589

/--
Is $n > 9$ a prime whenever $n\varphi(n) \equiv 2 \pmod{\sigma(n)}$?
-/
@[category research open, question, AMS 11]
theorem mathoverflow_146589 :
    ∀ n : ℕ, 9 < n → n * n.totient ≡ 2 [MOD ArithmeticFunction.sigma 1 n] → n.Prime := by
  sorry

end Mathoverflow146589
