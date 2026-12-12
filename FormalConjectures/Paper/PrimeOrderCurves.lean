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
# Elliptic curves of prime order over a different prime field

Let $N > 3$ be prime. An elliptic curve over $\mathbb{F}_p$ with exactly $N$ points exists if and
only if $N$ lies in the Hasse interval of $p$ (Waterhouse). For $p = N$ this gives the anomalous
curves, which are weak for the discrete logarithm problem. It is open whether every prime $N > 3$
is the group order of an elliptic curve over some prime field $\mathbb{F}_p$ with $p \ne N$.
By the symmetry $N \in H_p \iff p \in H_N$ this asks for a prime $p \ne N$ in a window of width
about $4\sqrt{N}$ around $N$. It follows from Andrica's conjecture, which covers every prime
$N > 3$. A prime in $(x, x + \sqrt{x}]$ for all sufficiently large $x$ would give, by taking
$x = N$, such a prime $p$ for all sufficiently large prime $N$; since the statement asks for
every prime $N > 3$, the primes below an unspecified threshold would still have to be checked
separately.

*References:*
- R. Bröker and P. Stevenhagen, *Constructing elliptic curves of prime order*, Contemp. Math.
  **463** (2008), 17--28, [doi:10.1090/conm/463/09043](https://doi.org/10.1090/conm/463/09043).
  Section 2 states the Hasse-interval criterion and the anomalous case $p = N$.
- W. C. Waterhouse, *Abelian varieties over finite fields*, Ann. Sci. École Norm. Sup. (4)
  **2** (1969), 521--560, [doi:10.24033/asens.1183](https://doi.org/10.24033/asens.1183)
- N. P. Smart, *The discrete logarithm problem on elliptic curves of trace one*,
  J. Cryptology **12** (1999), 193--196,
  [doi:10.1007/s001459900052](https://doi.org/10.1007/s001459900052)
-/

@[expose] public section

namespace PrimeOrderCurves

/--
Every prime $N > 3$ is the number of points of an elliptic curve over $\mathbb{F}_p$ for some prime
$p \ne N$. The point count includes the point at infinity.
-/
@[category research open, AMS 11 14]
theorem exists_prime_order_curve_over_other_prime_field (N : ℕ) (hN : N.Prime) (hN3 : 3 < N) :
    ∃ p : ℕ, p.Prime ∧ p ≠ N ∧
      ∃ W : WeierstrassCurve (ZMod p), W.IsElliptic ∧ Nat.card W.toAffine.Point = N := by
  sorry

end PrimeOrderCurves
