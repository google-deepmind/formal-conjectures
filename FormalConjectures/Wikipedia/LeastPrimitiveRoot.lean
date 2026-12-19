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
# Vinogradov's least primitive root conjecture

For a prime $p$, let $g(p)$ denote the least positive primitive root modulo $p$, i.e. the smallest
positive integer $a$ whose multiplicative order in $(\mathbb{Z}/p\mathbb{Z})^\times$ is $p - 1$.

Finding a generator of $(\mathbb{Z}/p\mathbb{Z})^\times$ is a basic step in setting up finite-field
Diffie–Hellman and ElGamal parameters. Burgess (1962) proved unconditionally that
$g(p) \ll_\varepsilon p^{1/4 + \varepsilon}$, and Wang (1959) / Shoup (1992) proved under GRH that
$g(p) = O((\omega(p - 1))^6 (\log p)^2)$, where $\omega(m)$ is the number of distinct prime factors
of $m$. Unconditionally, Vinogradov's conjecture that $g(p) = O_\varepsilon(p^\varepsilon)$ for
every $\varepsilon > 0$ — and the stronger polylogarithmic conjecture $g(p) = O((\log p)^C)$ for
some constant $C > 0$ — remain open.

*References:*
- [MathWorld: Vinogradov's Least Primitive Root Conjecture](https://mathworld.wolfram.com/VinogradovsLeastPrimitiveRootConjecture.html)
- [Bu62] Burgess, D. A., *On character sums and primitive roots*,
  Proc. London Math. Soc. (3) **12** (1962), 179–192.
- [Sh92] Shoup, V., *Searching for primitive roots in finite fields*,
  Math. Comp. **58** (1992), 369–380.
- [OEIS A001918](https://oeis.org/A001918)
-/

@[expose] public section

open Filter

namespace LeastPrimitiveRoot

/-- The least positive primitive root modulo $p$: the smallest $a > 0$ whose multiplicative order
in $(\mathbb{Z}/p\mathbb{Z})^\times$ equals $p - 1$. -/
noncomputable def leastPrimitiveRoot (p : ℕ) : ℕ :=
  sInf {a : ℕ | 0 < a ∧ orderOf (a : ZMod p) = p - 1}

/-- $2$ is the least primitive root modulo $5$. -/
@[category test, AMS 11]
theorem leastPrimitiveRoot_five : leastPrimitiveRoot 5 = 2 := by
  have hord2 : orderOf (2 : ZMod 5) = 4 := by
    refine orderOf_eq_of_pow_and_pow_div_prime (by decide) (by decide) ?_
    intro q hq hqd
    have hq2 : q = 2 := by
      have hle := Nat.le_of_dvd (by decide) hqd
      interval_cases q <;> first | rfl | exact absurd hq (by decide) | exact absurd hqd (by decide)
    subst hq2
    decide
  have h2 : 2 ∈ {a : ℕ | 0 < a ∧ orderOf (a : ZMod 5) = 5 - 1} := ⟨by decide, by simpa using hord2⟩
  refine le_antisymm (Nat.sInf_le h2) (le_csInf ⟨2, h2⟩ ?_)
  rintro a ⟨ha, hord⟩
  by_contra! h
  have h1 : a = 1 := by omega
  subst h1
  simp at hord

/-- **Vinogradov's least primitive root conjecture**: for every $\varepsilon > 0$, the least
positive primitive root $g(p)$ modulo a prime $p$ satisfies $g(p) < p^\varepsilon$ for all
sufficiently large primes $p$. -/
@[category research open, AMS 11]
theorem leastPrimitiveRoot_lt_rpow (ε : ℝ) (hε : 0 < ε) :
    ∀ᶠ p in atTop, p.Prime → (leastPrimitiveRoot p : ℝ) < (p : ℝ) ^ ε := by
  sorry

/-- **Polylogarithmic least primitive root conjecture**: there exist constants $C, K > 0$ such
that $g(p) \le K (\log p)^C$ for all sufficiently large primes $p$. -/
@[category research open, AMS 11]
theorem leastPrimitiveRoot_polylog :
    ∃ C K : ℝ, 0 < C ∧ 0 < K ∧
      ∀ᶠ p in atTop, p.Prime → (leastPrimitiveRoot p : ℝ) ≤ K * (Real.log p) ^ C := by
  sorry

end LeastPrimitiveRoot
