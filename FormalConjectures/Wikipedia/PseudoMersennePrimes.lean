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
# Infinitely many pseudo-Mersenne (Crandall) primes $2^n - c$

Primes of the form $p = 2^n - c$ with small odd $c > 0$ — called *pseudo-Mersenne* or *Crandall
primes* — allow fast constant-time modular reduction using bit shifts and small multiplications.
They are the standard field moduli behind modern elliptic-curve and MAC primitives, most notably
$2^{255} - 19$ (Curve25519 / Ed25519 in TLS 1.3, SSH, and WireGuard), $2^{130} - 5$ (Poly1305), and
$2^{521} - 1$ (NIST P-521).

Just as it is open whether there are infinitely many Mersenne primes ($c = 1$), it is open whether
the Curve25519 family $2^n - 19$ contains infinitely many primes. For a general odd $c \ge 1$ the
same question need not be open: a covering system can make $2^n - c$ composite for every large
$n$, as with Sierpiński and Riesel numbers. The conjecture below is only the case $c = 19$.

*References:*
- [Wikipedia: Mersenne prime](https://en.wikipedia.org/wiki/Mersenne_prime)
- [Cr92] Crandall, R. E., *Method and apparatus for public key exchange in a cryptographic system*,
  U.S. Patent 5,159,632 (1992).
- [Be06] Bernstein, D. J., *Curve25519: new Diffie-Hellman speed records*,
  PKC 2006, LNCS 3958, pp. 207–228.
- [OEIS A096819](https://oeis.org/A096819)
-/

@[expose] public section

namespace PseudoMersennePrimes

/-- $2^5 - 19 = 13$ is the smallest prime of the form $2^n - 19$. -/
@[category test, AMS 11]
theorem two_pow_five_sub_nineteen_prime : (2 ^ 5 - 19).Prime := by
  decide

/-- $2^7 - 19 = 109$ is prime. -/
@[category test, AMS 11]
theorem two_pow_seven_sub_nineteen_prime : (2 ^ 7 - 19).Prime := by
  decide

/-- Are there infinitely many exponents $n$ such that $2^n - 19$ (the Curve25519 / Ed25519
pseudo-Mersenne prime family, OEIS A096819) is prime? -/
@[category research open, question, AMS 11]
theorem infinite_primes_two_pow_sub_nineteen :
    Set.Infinite {n : ℕ | (2 ^ n - 19).Prime} := by
  sorry

end PseudoMersennePrimes
