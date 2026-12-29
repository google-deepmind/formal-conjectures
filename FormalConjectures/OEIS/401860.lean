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

/-! # OEIS A401860

Let $a(n)$ be the least $k > 0$ such that either $n+k$ is a square and $n \cdot k$ is a triangular number, 
or $n \cdot k$ is a square and $n+k$ is a triangular number. If no such $k$ exists, $a(n) = -1$.
The conjecture states that there are infinitely many $n$ such that $a(n) = -1$.

*References:*
- [OEIS A401860](https://oeis.org/A401860)
-/

@[expose] public section

namespace OeisA401860

/-- A number $m$ is triangular if $2m = t(t+1)$ for some $t \in \mathbb{N}$. -/
def IsTriangular (m : ℕ) : Prop := ∃ t : ℕ, 2 * m = t * (t + 1)

/-- The condition for $k$ to be a valid successor of $n$. -/
def Good (n k : ℕ) : Prop :=
  (IsSquare (n + k) ∧ IsTriangular (n * k)) ∨ (IsSquare (n * k) ∧ IsTriangular (n + k))

/-- There exist infinitely many $n$ such that no $k > 0$ satisfies the condition `Good n k`. -/
@[category research open, AMS 11]
theorem conjecture_infinitely_many_no_k :
    Set.Infinite {n : ℕ | 0 < n ∧ ∀ k : ℕ, 0 < k → ¬ Good n k} := by
  sorry

end OeisA401860
