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
# OEIS A403632

Numbers $k$ such that $\psi(k) = \varphi(\sigma(k))$, where $\psi$ is the Dedekind psi function
(OEIS A001615), $\varphi$ is Euler's totient and $\sigma$ is the sum of divisors.

*References:*
- [OEIS A403632](https://oeis.org/A403632)
- [OEIS A001615](https://oeis.org/A001615)
- [OEIS A053182](https://oeis.org/A053182)
-/

@[expose] public section

open ArithmeticFunction

namespace OeisA403632

/-- The Dedekind psi function $\psi(n) = n \prod_{p \mid n} (1 + 1/p)$. -/
def dedekindPsi (n : ℕ) : ℕ :=
  ∏ p ∈ n.primeFactors, (p + 1) * p ^ (n.factorization p - 1)

/-- OEIS A403632 conjecture: $\psi(k) = \varphi(\sigma(k))$ if and only if $k = m^2$ for a
squarefree $m$ all of whose prime factors $p$ satisfy that $p^2 + p + 1$ is prime. -/
@[category research open, AMS 11]
theorem psi_eq_totient_sigma_iff (k : ℕ) (hk : 1 ≤ k) :
    dedekindPsi k = Nat.totient (sigma 1 k) ↔
      ∃ m : ℕ, k = m ^ 2 ∧ Squarefree m ∧ ∀ p ∈ m.primeFactors, Nat.Prime (p ^ 2 + p + 1) := by
  sorry

/-- $\psi(36) = 72$. -/
@[category test, AMS 11]
theorem dedekindPsi_36 : dedekindPsi 36 = 72 := by native_decide

end OeisA403632
