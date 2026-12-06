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
# Difference of digit sums in base 3 and base 2

Difference of sums of digits of $n$ in ternary and in binary:
$$a(n) = \sum \mathrm{digits}_3(n) - \sum \mathrm{digits}_2(n).$$

*References:*
- [A180017](https://oeis.org/A180017)-/

@[expose] public section

namespace OeisA180017

/-- Difference of sums of digits of $n$ in ternary and in binary. -/
def a (n : ℕ) : ℤ :=
  (Nat.digits 3 n).sum - (Nat.digits 2 n).sum

@[category test, AMS 11]
theorem a_0 : a 0 = 0 := by norm_num [a]

@[category test, AMS 11]
theorem a_1 : a 1 = 0 := by norm_num [a]

@[category test, AMS 11]
theorem a_2 : a 2 = 1 := by norm_num [a]

@[category test, AMS 11]
theorem a_3 : a 3 = -1 := by norm_num [a]

@[category test, AMS 11]
theorem a_4 : a 4 = 1 := by norm_num [a]

set_option linter.style.formal_proof_palomar false in
/--
"This sequence is positive on average, since 1/log(3) > 1/log(4). Do all integers appear
infinitely often?" - Charles R Greathouse IV, Feb 07 2013.

The answer is yes: every integer `z` occurs infinitely often as `s_3(n) - s_2(n)`.
-/
@[category research solved, AMS 11, formal_proof using lean4 at
  "https://github.com/miraleung/formal-conjectures-proofs/blob/1748fe8dcc3c2b9505b7a0cca9d893f4eeb596d3/oeis-180017/Solution.lean"]
theorem conjecture (z : ℤ) : Set.Infinite {n : ℕ | a n = z} := by
  sorry

end OeisA180017
