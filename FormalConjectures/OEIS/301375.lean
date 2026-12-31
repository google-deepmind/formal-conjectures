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
# Zhi-Wei Sun's conjecture on representations as sums of four squares

Number of representations of $n$ as $x^2 + y^2 + z^2 + w^2$ with $w > 0$,
$x(y + 3z)$ a cube or half a cube, and $y \le z \le w$ if $x = 0$.

*References:*
- [A301375](https://oeis.org/A301375)
-/

@[expose] public section

namespace OeisA301375

/-- Predicate for a quadruple (x, y, z, w) satisfying the A301375 conditions for n. -/
def IsValidQuad (n x y z w : ℕ) : Prop :=
  x ^ 2 + y ^ 2 + z ^ 2 + w ^ 2 = n ∧
  0 < w ∧
  ((∃ k : ℕ, x * (y + 3 * z) = k ^ 3) ∨ (∃ k : ℕ, 2 * (x * (y + 3 * z)) = k ^ 3)) ∧
  (x = 0 → y ≤ z ∧ z ≤ w)

/-- Number of valid quadruples (x, y, z, w) representing n. -/
noncomputable def a (n : ℕ) : ℕ :=
  Set.ncard { q : ℕ × ℕ × ℕ × ℕ | IsValidQuad n q.1 q.2.1 q.2.2.1 q.2.2.2 }

/-- Zhi-Wei Sun's conjecture: every positive integer n has at least one representation. -/
@[category research open, AMS 11]
theorem conjecture : ∀ n : ℕ, 0 < n → 0 < a n := by
  sorry

end OeisA301375
