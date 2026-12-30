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
# Mathoverflow 478520

Let $S(N)$ be the symmetric group on $N$ letters. Consider matrices $A_N$ and $B_N$ of size 
$N^2 \times N!$ indexed by $(i, j) \in \{1, \dots, N\}^2$ and $w \in S(N)$.
$A_N(i, j, w) = 1$ if $w(i) = j$, else $0$.
$B_N(i, j, w) = 1$ if $w(i) = j$ and $w(j) \neq i$, $-1$ if $w(j) = i$ and $w(i) \neq j$, else $0$.

Conjectures:
1. $\operatorname{rank}(A_N) = (N-1)^2 + 1$.
2. $\operatorname{rank}(B_N) = \frac{(N-2)(N-1)}{2}$.

*References:*
- [mathoverflow/478520](https://mathoverflow.net/questions/478520), asked by user
  [*Nikita Safonkin*](https://mathoverflow.net/users/170524/nikita-safonkin).
-/

@[expose] public section

namespace Mathoverflow478520

open Matrix Equiv

/-- Matrix $A_N$ defined by $A(i, j, w) = 1$ if $w(i) = j$. -/
def A (n : ℕ) : Matrix (Fin n × Fin n) (Perm (Fin n)) ℚ :=
  fun ij w => if w ij.1 = ij.2 then 1 else 0

/-- Matrix $B_N$ defined by the signed swap condition. -/
def B (n : ℕ) : Matrix (Fin n × Fin n) (Perm (Fin n)) ℚ :=
  fun ij w =>
    if w ij.1 = ij.2 ∧ w ij.2 ≠ ij.1 then 1
    else if w ij.2 = ij.1 ∧ w ij.1 ≠ ij.2 then -1
    else 0

/-- Conjecture: for every $N \geq 1$, the rank of $A_N$ is $(N-1)^2 + 1$ and the rank of
$B_N$ is $(N-2)(N-1)/2$. -/
@[category research open, AMS 15]
theorem mathoverflow_478520 (n : ℕ) (h : 1 ≤ n) :
    (A n).rank = (n - 1) ^ 2 + 1 ∧ (B n).rank = (n - 2) * (n - 1) / 2 := by
  sorry

end Mathoverflow478520
