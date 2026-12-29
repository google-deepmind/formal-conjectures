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
# Mathoverflow 84797

Are there infinitely many pairs of distinct Fibonacci numbers $F_j < F_k$ such that
$F_k - F_j$ is a square? Here $F_0 = 0$, $F_1 = 1$, and the indices are nonnegative, as in the
computations reported in the question. The Fibonacci numbers need not be consecutive.

*References:*
- [mathoverflow/84797](https://mathoverflow.net/questions/84797), asked by user
  [*joro*](https://mathoverflow.net/users/12481/joro).
-/

@[expose] public section

namespace Mathoverflow84797

/-- Are there infinitely many pairs $(j, k)$ such that $F_j < F_k$ and $F_k - F_j$ is a
square? -/
@[category research open, question, AMS 11]
theorem mathoverflow_84797 :
    {p : ℕ × ℕ | Nat.fib p.1 < Nat.fib p.2 ∧
      IsSquare (Nat.fib p.2 - Nat.fib p.1)}.Infinite := by
  sorry

end Mathoverflow84797
