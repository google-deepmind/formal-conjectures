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
# Mathoverflow 17058

Which entries of Pascal's triangle are factorials? Apart from the trivial entries on the
diagonals $k = 0, 1, n-1, n$, the only known solutions of $\binom{n}{k} = m!$ are
$\binom{4}{2} = 3!$, $\binom{10}{3} = \binom{10}{7} = 5!$ and
$\binom{16}{2} = \binom{16}{14} = 5!$.

Nair and Shorey showed that, assuming Baker's explicit $abc$ conjecture, there are no others.
This is a special case of the problem of writing a factorial as a nontrivial product of
factorials, which is Erdős Problem 373.

*References:*
- [mathoverflow/17058](https://mathoverflow.net/questions/17058), asked by user
  [*Rob Gross*](https://mathoverflow.net/users/4377/rob-gross).
- [OEIS A003135](https://oeis.org/A003135)
-/

@[expose] public section

namespace Mathoverflow17058

open scoped Nat

/-- The known solution $\binom{16}{2} = 5!$. -/
@[category test, AMS 11]
theorem choose_sixteen_two : Nat.choose 16 2 = (5)! := by
  decide

/-- If $2 \le k \le n - 2$ and $\binom{n}{k} = m!$, must this be one of the five known
solutions? -/
@[category research open, question, AMS 5 11]
theorem mathoverflow_17058 :
    ∀ n k m : ℕ, 2 ≤ k → k + 2 ≤ n → Nat.choose n k = m ! →
      (n = 4 ∧ k = 2) ∨ (n = 10 ∧ (k = 3 ∨ k = 7)) ∨ (n = 16 ∧ (k = 2 ∨ k = 14)) := by
  sorry

end Mathoverflow17058
