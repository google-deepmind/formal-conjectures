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
# Diophantine pairs of triangular numbers

A `D(n)` pair of triangular numbers is a pair of distinct triangular numbers `T a` and `T b`, with
`T k = k * (k + 1) / 2`, such that `T a * T b + n` is a perfect square.

The paper shows that no `D(n)` triangular pair exists when `n ≡ 2` or `5 (mod 9)`, since the
residues of `T a * T b + n` modulo `9` are then never squares. A search over `1 ≤ a ≤ 10^5` finds
no such pair for the sporadic values `n = 12, 17, 42`, which are not explained by a congruence
obstruction. The authors conjecture that infinitely many such values of `n` exist.

*Reference:* [arxiv/2608.27697](https://arxiv.org/abs/2608.27697)
**Diophantine m-tuples of Triangular Numbers**
by *Sounak Bagchi and Christian Zhou-Zheng*
-/

@[expose] public section

namespace Arxiv.«2608.27697»

/-- `n` admits a `D(n)` pair of triangular numbers: two distinct positive triangular numbers
whose product plus `n` is a perfect square. -/
def HasTriangularPair (n : ℕ) : Prop :=
  ∃ a b : ℕ, 0 < a ∧ 0 < b ∧ a ≠ b ∧
    IsSquare ((a * (a + 1) / 2) * (b * (b + 1) / 2) + n)

/--
**Sporadic values (Conjecture 12).** There are infinitely many positive integers
`n ≢ 2, 5 (mod 9)` for which no `D(n)` pair of triangular numbers exists.
-/
@[category research open, AMS 11]
theorem infinite_sporadic_no_triangular_pair :
    {n : ℕ | 0 < n ∧ n % 9 ≠ 2 ∧ n % 9 ≠ 5 ∧ ¬ HasTriangularPair n}.Infinite := by
  sorry

end Arxiv.«2608.27697»
