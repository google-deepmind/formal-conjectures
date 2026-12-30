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
# OEIS A124978

The sequence A124978 gives the smallest positive number that has exactly $n$ different
partitions as a sum of four squares. It is asked whether $a(n)$ always exists: for every
positive integer $n$, is there a positive integer that can be written as a sum of four
squares in exactly $n$ ways, counting partitions with the summands in nonincreasing order
and allowing zeros?

*References:*
- [OEIS A124978](https://oeis.org/A124978)
-/

@[expose] public section

namespace OeisA124978

/-- The number of partitions of $m$ into four squares, counted as tuples
$a \geq b \geq c \geq d \geq 0$ with $a^2 + b^2 + c^2 + d^2 = m$. -/
def countFourSquares (m : ℕ) : ℕ :=
  (Finset.filter (fun p : ℕ × ℕ × ℕ × ℕ =>
    let (a, b, c, d) := p
    a ^ 2 + b ^ 2 + c ^ 2 + d ^ 2 = m ∧ d ≤ c ∧ c ≤ b ∧ b ≤ a)
    (Finset.product (Finset.range (m + 1))
      (Finset.product (Finset.range (m + 1))
        (Finset.product (Finset.range (m + 1)) (Finset.range (m + 1)))))).card

/-- For every $n \geq 1$, some positive integer $m$ has exactly $n$ partitions into four squares. -/
@[category research open, AMS 11]
theorem every_count_four_squares : ∀ n : ℕ, 1 ≤ n → ∃ m : ℕ, 1 ≤ m ∧ countFourSquares m = n := by
  sorry

end OeisA124978
