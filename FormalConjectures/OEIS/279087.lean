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
# OEIS A279087

A number $m$ is pandigital in base $b$ if every digit from $\{0, 1, \dots, b-1\}$
appears in the base-$b$ representation of $m$. The sequence A279087 represents
the smallest number $k$ such that $k^j$ is pandigital in base $n$ for every $j > 0$.
It is conjectured that $694^j$ is pandigital in base $5$ for all $j > 0$.

*References:*
- [OEIS A279087](https://oeis.org/A279087)
-/

@[expose] public section

namespace OeisA279087

/-- A number $m$ is pandigital in base $5$ if every digit $d \in \{0, 1, 2, 3, 4\}$
appears in the base-5 representation of $m$. -/
def IsPandigital5 (m : ℕ) : Prop :=
  ∀ d : ℕ, d < 5 → d ∈ Nat.digits 5 m

/-- Conjecture: $694^j$ is pandigital in base $5$ for every $j > 0$. -/
@[category research open, AMS 11]
theorem conjecture_694_pandigital_base_5 :
    ∀ j : ℕ, 0 < j → IsPandigital5 (694 ^ j) := by
  sorry

/-- Test: $694^1 = 694$ is pandigital in base $5$. -/
@[category test, AMS 11]
theorem test_694_is_pandigital : IsPandigital5 694 := by
  unfold IsPandigital5
  intro d hd
  have h : Nat.digits 5 694 = [4, 3, 2, 0, 1] := by norm_num
  rw [h]
  interval_cases d <;> simp

end OeisA279087
