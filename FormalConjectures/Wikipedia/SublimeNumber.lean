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
# Sublime numbers

A **sublime number** is a positive integer $n$ such that both the number of positive divisors of
$n$ and the sum of the positive divisors of $n$ are perfect numbers (\`OEIS A081357\`). The concept
was introduced by Kevin Brown in 1995.

For example, $12$ has $6$ positive divisors and they sum to $28$, and both $6$ and $28$ are
perfect, so $12$ is sublime. Only two sublime numbers are known: $12$ and
$$2^{126}(2^{61}-1)(2^{31}-1)(2^{19}-1)(2^{7}-1)(2^{5}-1)(2^{3}-1),$$
a $76$-digit number found by Hickerson in 1995. It is not known whether any odd sublime number
exists.

*References:*
- [Wikipedia, Sublime number](https://en.wikipedia.org/wiki/Sublime_number)
- [OEIS A081357](https://oeis.org/A081357)
- [Wolfram MathWorld, Sublime Number](https://mathworld.wolfram.com/SublimeNumber.html)
- [K. Brown, Sublime Numbers](https://www.mathpages.com/home/kmath202/kmath202.htm)
-/

@[expose] public section

namespace SublimeNumber

open scoped ArithmeticFunction.sigma

/--
A *sublime number* is a positive integer $n$ such that the number of positive divisors of $n$ and
the sum of the positive divisors of $n$ are both perfect numbers.
-/
def IsSublime (n : ℕ) : Prop :=
  0 < n ∧ Nat.Perfect n.divisors.card ∧ Nat.Perfect (σ 1 n)

instance (n : ℕ) : Decidable (IsSublime n) :=
  inferInstanceAs (Decidable (0 < n ∧ Nat.Perfect n.divisors.card ∧ Nat.Perfect (σ 1 n)))

/--
**Odd sublime numbers.** Is there an odd sublime number?
The formal statement below is the conjectured negative answer: no odd sublime number exists.
-/
@[category research open, question, AMS 11]
theorem odd_sublime_number : ∀ n : ℕ, IsSublime n → Even n := by
  sorry

/-- $12$ is sublime: it has $6$ divisors and their sum is $28$, and both are perfect. -/
@[category test, AMS 11]
theorem isSublime_twelve : IsSublime 12 := by
  decide +kernel

/-- $6$ is not sublime: it has $4$ divisors, and $4$ is not perfect. -/
@[category test, AMS 11]
theorem not_isSublime_six : ¬ IsSublime 6 := by
  decide +kernel

/-- $28$ is not sublime: it has $6$ divisors, but their sum is $56$, which is not perfect. -/
@[category test, AMS 11]
theorem not_isSublime_twentyEight : ¬ IsSublime 28 := by
  decide +kernel

/-- No number up to $100$ other than $12$ is sublime. -/
@[category test, AMS 11]
theorem isSublime_le_hundred (n : ℕ) (hn : n ≤ 100) : IsSublime n ↔ n = 12 := by
  revert n
  decide +kernel

end SublimeNumber
