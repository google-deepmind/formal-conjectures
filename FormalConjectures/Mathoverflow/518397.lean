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
# Mathoverflow 518397

Partition the sequence of primes into consecutive blocks of lengths $2, 3, 4, \ldots$:
$(2,3)$, $(5,7,11)$, $(13,17,19,23)$, and so on. For the block $(p_1, \ldots, p_n)$ with
$n \geq 3$, let $M$ be the matrix whose entry $m_{ij}$ is $1$ if $p_j$ divides $2^{p_i-1}-1$
and $0$ otherwise. It is conjectured that $\det M = 1$ for every such block.

*References:*
- [mathoverflow/518397](https://mathoverflow.net/questions/518397), asked by user
  [*MaximkaRpeka123*](https://mathoverflow.net/users/561042/maximkarpeka123).
-/

@[expose] public section

namespace Mathoverflow518397

/-- The number of primes preceding the block of length $n$, namely $2 + 3 + \cdots + (n-1)$. -/
def offset (n : ℕ) : ℕ :=
  ∑ k ∈ Finset.Ico 2 n, k

/-- The $i$-th prime (zero-indexed) in the block of length $n$. -/
noncomputable def blockPrime (n : ℕ) (i : Fin n) : ℕ :=
  Nat.nth Nat.Prime (offset n + i)

/-- The matrix with entry $1$ if the column prime divides $2^{p-1}-1$, where $p$ is the row
prime, and entry $0$ otherwise. -/
noncomputable def M (n : ℕ) : Matrix (Fin n) (Fin n) ℤ :=
  fun i j => if blockPrime n j ∣ 2 ^ (blockPrime n i - 1) - 1 then 1 else 0

/-- The determinant of $M$ is $1$ for every block of length at least $3$. -/
@[category research open, AMS 11 15]
theorem mathoverflow_518397 : ∀ n : ℕ, 3 ≤ n → (M n).det = 1 := by
  sorry

@[category test, AMS 11]
theorem offsets : offset 3 = 2 ∧ offset 4 = 5 ∧ offset 5 = 9 := by
  decide

end Mathoverflow518397
