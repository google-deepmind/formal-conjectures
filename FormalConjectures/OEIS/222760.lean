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
# OEIS A222760

OEIS A222760 lists, for $n \geq 1$, the conjectured least prime $p$ such that
$\binom{nq}{q} \equiv n \pmod{q^3}$ for every prime $q \geq p$.
The existence of such a prime for every $n \geq 1$ is conjectural.

*References:*
- [OEIS A222760](https://oeis.org/A222760)
-/

@[expose] public section

namespace OeisA222760

/-- For every $n \geq 1$, the congruence $\binom{nq}{q} \equiv n \pmod{q^3}$ holds
for all sufficiently large primes $q$. -/
@[category research open, AMS 5 11]
theorem eventually_choose_mul_modEq :
    ∀ n : ℕ, 1 ≤ n → ∃ p : ℕ, p.Prime ∧ ∀ q : ℕ, q.Prime → p ≤ q →
      Int.ModEq ((q : ℤ) ^ 3) (Nat.choose (n * q) q : ℤ) (n : ℤ) := by
  sorry

/-- The congruence holds for $n = 2$ and $q = 5$. -/
@[category test, AMS 11]
theorem example_two_five :
    Int.ModEq ((5 : ℤ) ^ 3) (Nat.choose (2 * 5) 5 : ℤ) (2 : ℤ) := by
  decide

end OeisA222760
