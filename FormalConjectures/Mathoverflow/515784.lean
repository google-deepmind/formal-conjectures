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
# Mathoverflow 515784: Existence of binary pinwheel squares

An integer $m>1$ is a pinwheel square if it is a perfect square and its binary digits, written
row by row, form a square matrix that is invariant under a quarter-turn. The standard binary
expansion is used, without leading zeros. The asker found no examples up to $10\times10$, and a
comment reports an exhaustive search up to $15\times15$.

*References:*
- [mathoverflow/515784](https://mathoverflow.net/questions/515784).
- Asked by [*Philip Weiss*](https://mathoverflow.net/users/477593/philip-weiss).
-/

@[expose] public section

namespace Mathoverflow515784

/-- The binary digit of $m$ in row $r$ and column $c$ of a $k\times k$ grid, filled from the
most significant digit, row by row. -/
def gridBit (m k r c : ℕ) : Bool :=
  m.testBit (k * k - 1 - (r * k + c))

/-- The integer $m>1$ is a square whose binary expansion has exactly $k^2$ digits for some $k$,
and whose $k\times k$ digit grid is unchanged by a quarter-turn. -/
def IsPinwheelSquare (m : ℕ) : Prop :=
  1 < m ∧ IsSquare m ∧ ∃ k : ℕ, (Nat.digits 2 m).length = k * k ∧
    ∀ r < k, ∀ c < k, gridBit m k r c = gridBit m k c (k - 1 - r)

/-- Does a binary pinwheel square exist? -/
@[category research open, question, AMS 5 11]
theorem mathoverflow_515784 : ∃ m : ℕ, IsPinwheelSquare m := by
  sorry

end Mathoverflow515784
