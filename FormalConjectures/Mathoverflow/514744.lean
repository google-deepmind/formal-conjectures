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
# Mathoverflow 514744

For $m, n > 1$, let $T(m, n)$ be the number of spanning trees of the $m \times n$ grid graph.
It is conjectured that the only cases where $T(m, n)$ is a perfect square occur
when $m = n$ and $n$ is either an odd square or twice a square.

*References:*
- [mathoverflow/514744](https://mathoverflow.net/questions/514744), asked by user
  [*Philip Weiss*](https://mathoverflow.net/users/477593/philip-weiss).
-/

@[expose] public section

namespace Mathoverflow514744

open SimpleGraph

/-- The number of spanning trees of the $m \times n$ grid graph. -/
noncomputable def T (m n : ℕ) : ℕ :=
  {H : (pathGraph m □ pathGraph n).Subgraph | H.IsSpanning ∧ H.coe.IsTree}.ncard

/--
For $m, n > 1$, if the number of spanning trees of the $m \times n$ grid graph is a perfect
square, then $m = n$ and $n$ is an odd square or twice a square.
-/
@[category research open, question, AMS 5]
theorem mathoverflow_514744 :
    ∀ m n : ℕ, 1 < m → 1 < n → IsSquare (T m n) →
      m = n ∧ ((Odd n ∧ IsSquare n) ∨ ∃ k, n = 2 * k ^ 2) := by
  sorry

end Mathoverflow514744
