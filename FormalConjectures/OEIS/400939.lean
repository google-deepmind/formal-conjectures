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
# OEIS A400939

The halving Recaman walk $a(n)$ is defined by $a(1) = 1$ and for $n > 1$:
$a(n) = a(n-1)/2$ if $a(n-1)$ is even and $a(n-1)/2 \notin \{a(1), \dots, a(n-1)\}$,
otherwise $a(n) = a(n-1) + n$.
It is conjectured that this sequence is a permutation of the positive integers, or at least that every positive integer appears in the sequence.

*References:*
- [OEIS A400939](https://oeis.org/A400939)
-/

@[expose] public section

namespace OeisA400939

/-- The state of the halving Recamán walk after `n` steps: the current value together with the
finite set of values seen so far. Index `n` corresponds to OEIS index `n`. -/
def state : ℕ → ℕ × Finset ℕ
  | 0 => (0, ∅)
  | 1 => (1, {1})
  | n + 1 =>
    let prev := state n
    if prev.1 % 2 = 0 ∧ prev.1 / 2 ∉ prev.2 then
      (prev.1 / 2, insert (prev.1 / 2) prev.2)
    else
      (prev.1 + (n + 1), insert (prev.1 + (n + 1)) prev.2)

/-- The value of the sequence at index n. -/
def val (n : ℕ) : ℕ := (state n).1

/-- Conjecture: Every positive integer appears in the sequence. -/
@[category research open, AMS 11]
theorem every_positive_integer_appears :
    ∀ m : ℕ, 1 ≤ m → ∃ n : ℕ, 1 ≤ n ∧ val n = m := by
  sorry

/-- Test case: a(2) = 3 -/
@[category test, AMS 11]
theorem test_a2 : val 2 = 3 := by
  rfl

/-- Test case: a(3) = 6 -/
@[category test, AMS 11]
theorem test_a3 : val 3 = 6 := by
  rfl

/-- Test case: a(5) = 5 -/
@[category test, AMS 11]
theorem test_a5 : val 5 = 5 := by
  -- Sequence: a(1)=1, a(2)=3, a(3)=6, a(4)=10, a(5)=5
  rfl

end OeisA400939
