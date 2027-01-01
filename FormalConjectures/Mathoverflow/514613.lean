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
# Mathoverflow 514613

For each $n\ge 1$, let $G_n$ be the graph on the vertices $1,2,\dots,n$ in which two distinct
vertices $i$ and $j$ are joined when $|i-j|$ is prime. Is the adjacency matrix of $G_n$
nonsingular for every $n\ge 4$? This was conjectured by Zhi-Wei Sun in 2013.

*References:*
- [mathoverflow/514613](https://mathoverflow.net/questions/514613), asked by user
  [*Philip Weiss*](https://mathoverflow.net/users/477593/philip-weiss).
- [A228638](https://oeis.org/A228638)
-/

@[expose] public section

namespace Mathoverflow514613

/-- The adjacency matrix of the graph on the vertices $1,\dots,n$ with an edge between distinct
vertices whose distance is prime. The indexing by `Fin n` is a shift by one, which preserves
distances. -/
def primeDifferenceMatrix (n : ℕ) : Matrix (Fin n) (Fin n) ℤ :=
  fun i j => if (Nat.dist i.val j.val).Prime then 1 else 0

/-- Is the prime-difference matrix nonsingular for every $n\ge 4$? -/
@[category research open, question, AMS 5 11 15]
theorem mathoverflow_514613 :
    ∀ n : ℕ, 4 ≤ n → (primeDifferenceMatrix n).det ≠ 0 := by
  sorry

/-- The prime-difference matrix for $n=1$ is singular. -/
@[category test, AMS 5 11 15]
theorem mathoverflow_514613.test_one : (primeDifferenceMatrix 1).det = 0 := by
  decide

end Mathoverflow514613
