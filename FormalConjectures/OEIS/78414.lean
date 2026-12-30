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
# OEIS A078414

The sequence $a(n)$ is defined by $a(0) = 1, a(1) = 1$, and for $n \geq 2$,
$a(n) = (a(n-1) + a(n-2)) / 7^k$, where $7^k$ is the highest power of 7 dividing
$a(n-1) + a(n-2)$. It is conjectured that this sequence is bounded.

*References:*
- [OEIS A078414](https://oeis.org/A078414).
-/

@[expose] public section

namespace OeisA078414

/-- The recursive definition of the sequence $a(n)$ dividing out powers of 7. -/
def a : ℕ → ℕ
  | 0 => 1
  | 1 => 1
  | n + 2 =>
    let sum := a (n + 1) + a n
    sum / (7 ^ (Nat.factorization sum 7))

/-- Conjecture: The sequence defined by $a(n)$ is bounded. -/
@[category research open, AMS 11]
theorem oeis_a078414_bounded : ∃ B : ℕ, ∀ n : ℕ, a n ≤ B := by
  sorry

end OeisA078414
