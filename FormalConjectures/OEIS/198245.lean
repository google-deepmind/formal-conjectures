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
# OEIS A198245

Primes $p$ such that $p$ divides the $(p-3)$-th Euler number $E_{p-3}$.
These are often referred to as Euler primes or related to Vandiver primes.
It is conjectured that there are infinitely many such primes.

*References:*
- [OEIS A198245](https://oeis.org/A198245)
- [Z. W. Sun, "Euler numbers and primes", 2010](https://arxiv.org/abs/1001.4429)
-/

@[expose] public section

namespace OeisA198245

/-- The even-indexed Euler numbers `eulerEven n = E_{2n}`, defined by `E_0 = 1` and
`∑_{k=0}^{n} binom(2n, 2k) E_{2k} = 0` for `n ≥ 1`, equivalently from
`sech x = ∑ E_{2n} x^{2n}/(2n)!`. -/
noncomputable def eulerEven (n : ℕ) : ℤ :=
  Nat.strongRecOn n fun n ih =>
    if n = 0 then 1
    else
      -∑ k : {k // k ∈ Finset.range n},
        (Nat.choose (2 * n) (2 * k.1) : ℤ) *
          ih k.1 (Finset.mem_range.mp k.2)

/-- The `n`-th Euler number `E_n`: `eulerEven (n / 2)` when `n` is even, and `0` when `n` is odd. -/
noncomputable def euler (n : ℕ) : ℤ := if n % 2 = 0 then eulerEven (n / 2) else 0

/-- The conjecture states that there are infinitely many primes $p$ such that $p$ divides 
the $(p-3)$-th Euler number $E_{p-3}$. -/
@[category research open, AMS 11]
theorem infinitely_many_euler_primes :
    ∀ N : ℕ, ∃ p : ℕ, N < p ∧ p.Prime ∧ (p : ℤ) ∣ euler (p - 3) := by
  sorry

end OeisA198245
