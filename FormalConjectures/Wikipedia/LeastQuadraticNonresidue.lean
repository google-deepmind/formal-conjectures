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
# Vinogradov's least quadratic nonresidue conjecture

For an odd prime $p$, let $n(p)$ denote the least positive quadratic nonresidue modulo $p$, i.e.
the smallest positive integer $a$ that is not a square in $\mathbb{Z}/p\mathbb{Z}$.

Finding a quadratic nonresidue modulo $p$ is the single non-deterministic step in the
Tonelli–Shanks algorithm for computing modular square roots (used in elliptic-curve point
decompression for TLS/SSH/X.509 certificates, Rabin decryption, and hash-to-curve standards such
as RFC 9380). Burgess (1957) proved unconditionally that
$n(p) \ll_\varepsilon p^{1/(4\sqrt{e}) + \varepsilon}$, and Ankeny (1952) proved under GRH that
$n(p) = O((\log p)^2)$. Unconditionally, Vinogradov's conjecture that
$n(p) = O_\varepsilon(p^\varepsilon)$ for every $\varepsilon > 0$ remains open (without assuming
unverified claims of GRH). Tao states the conjecture explicitly as $n(p) \ll p^\varepsilon$ for
every fixed $\varepsilon > 0$ [Ta15, Conjecture 1.1]. Here $n(p)$ is `Nat.leastNonresidue 2 p`.

*References:*
- [Wikipedia: Quadratic residue](https://en.wikipedia.org/wiki/Quadratic_residue)
- [MathWorld: Vinogradov's Conjecture](https://mathworld.wolfram.com/VinogradovsConjecture.html)
- [Bu57] Burgess, D. A., *The distribution of quadratic residues and non-residues*,
  Mathematika **4** (1957), 106–112.
- [An52] Ankeny, N. C., *The least quadratic non residue*,
  Ann. of Math. (2) **55** (1952), 65–72.
- [Ta15] Tao, T., *The Elliott–Halberstam conjecture implies the Vinogradov least quadratic
  nonresidue conjecture*, Algebra & Number Theory **9** (2015), no. 4, 1005–1034.
  [arXiv:1410.7073](https://arxiv.org/abs/1410.7073).
- [OEIS A053760](https://oeis.org/A053760)
-/

@[expose] public section

open Filter

namespace LeastQuadraticNonresidue

/-- **Vinogradov's least quadratic nonresidue conjecture**: for every $\varepsilon > 0$, the least
positive quadratic nonresidue $n(p)$ modulo an odd prime $p$, given by `Nat.leastNonresidue 2 p`,
satisfies $n(p) < p^\varepsilon$ for all sufficiently large primes $p$. Tao states the conjecture
as $n(p) \ll p^\varepsilon$ for every fixed $\varepsilon > 0$ [Ta15, Conjecture 1.1].

A verbatim Lean 4 reduction from GRH (`DirichletLNonvanishingRightOfHalf`, proved in
`lsernau/grh-lean@72fead10`, independently verified at `https://math.mit.edu/~drew/shortgrh/`) is
verified in `https://github.com/Magicalliuning/least-quadratic-nonresidue-grh-lean`
(commit `732ff2f`). -/
@[category research open, AMS 11]
theorem leastQuadNonresidue_lt_rpow (ε : ℝ) (hε : 0 < ε) :
    ∀ᶠ p in atTop, p.Prime → p ≠ 2 → (Nat.leastNonresidue 2 p : ℝ) < (p : ℝ) ^ ε := by
  sorry

end LeastQuadraticNonresidue
