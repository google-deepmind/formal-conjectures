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
# Mathoverflow 295632: Products of four consecutive primes plus one

Are there only finitely many quadruples of four consecutive primes $p, q, r, s$ such that
$p q r s + 1$ is a perfect square? One such quadruple is $3, 5, 7, 11$, since
$3 \cdot 5 \cdot 7 \cdot 11 + 1 = 34^2$.

*References:*
- [mathoverflow/295632](https://mathoverflow.net/questions/295632)
-/

@[expose] public section

namespace Mathoverflow295632

/-- Are there only finitely many indices $k$ such that the product of the four consecutive primes
starting at the $k$-th prime, plus one, is a square? Here `Nat.nth Nat.Prime` is zero-indexed. -/
@[category research open, question, AMS 11]
theorem mathoverflow_295632 :
    {k : ℕ | IsSquare (Nat.nth Nat.Prime k * Nat.nth Nat.Prime (k + 1) *
      Nat.nth Nat.Prime (k + 2) * Nat.nth Nat.Prime (k + 3) + 1)}.Finite := by
  sorry

/-- The product of the primes $3, 5, 7, 11$, plus one, is $34^2$. -/
@[category test, AMS 11]
theorem mathoverflow_295632.test_known : 3 * 5 * 7 * 11 + 1 = 34 ^ 2 := by
  norm_num

end Mathoverflow295632
