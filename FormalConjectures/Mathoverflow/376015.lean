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
# Mathoverflow 376015: Products of consecutive primes equal to $N^d \pm 1$

Let $p_0 = 2, p_1 = 3, p_2 = 5, \dots$ be the increasing sequence of all primes. For
$m \in \mathbb{Z}_{\geq 0}$ and $d, n, N \in \mathbb{N}_{\geq 2}$ with $m < n$, if
$$N^d \pm 1 = p_m \cdots p_n,$$
then the primes $p_m, \dots, p_n$ are called teammates, and $s = n - m + 1$ is the size of the
team. For example, $10^3 + 1 = 7 \cdot 11 \cdot 13$ gives a team of size $3$.

Are there infinitely many teams of size greater than $2$? A later edit of the post also asks about
"near misses" $N^d \pm 1 = M^r \cdot p_m \cdots p_n$; only the original question is formalized
here.

*References:*
- [mathoverflow/376015](https://mathoverflow.net/questions/376015).
-/

@[expose] public section

namespace Mathoverflow376015

/-- The primes $p_m, \dots, p_n$ form a team: $m < n$ and their product equals $N^d + 1$ or
$N^d - 1$ for some integers $N, d \geq 2$. -/
def IsTeam (m n : ℕ) : Prop :=
  m < n ∧ ∃ N d : ℕ, 2 ≤ N ∧ 2 ≤ d ∧
    ((∏ k ∈ Finset.Icc m n, Nat.nth Nat.Prime k) = N ^ d + 1 ∨
      (∏ k ∈ Finset.Icc m n, Nat.nth Nat.Prime k) + 1 = N ^ d)

/-- Are there infinitely many teams of consecutive primes of size $s = n - m + 1 > 2$ whose
product is $N^d \pm 1$ for some $N, d \geq 2$? -/
@[category research open, question, AMS 11]
theorem mathoverflow_376015 : {mn : ℕ × ℕ | IsTeam mn.1 mn.2 ∧ 2 < mn.2 - mn.1 + 1}.Infinite := by
  sorry

end Mathoverflow376015
