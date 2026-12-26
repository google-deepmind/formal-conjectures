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
# Mathoverflow 461569: Squares whose decimal digits sum to nine

Let $f(m)$ denote the sum of the decimal digits of $m$. Is there an integer $n > 375501$
with $f(n^2) = 9$ that is not of any of the forms
$$10k, \qquad 10^a + 10^b + 1, \qquad 5 \cdot 10^a + 1, \qquad 10^a + 5,$$
where $k > 0$ and $a \ge b \ge 0$? A further question asks whether there are only finitely many
such nontrivial $n$.

*References:*
- [mathoverflow/461569](https://mathoverflow.net/questions/461569).
- Asked by [*Lingling Tong*](https://mathoverflow.net/users/520102/lingling-tong).
- [OEIS A384094](https://oeis.org/A384094).
- [OEIS A384095](https://oeis.org/A384095).
- [OEIS A215614](https://oeis.org/A215614).
-/

@[expose] public section

namespace Mathoverflow461569

/-- The sum of the decimal digits of $m$. -/
def digitSum (m : ℕ) : ℕ :=
  (Nat.digits 10 m).sum

/-- The families excluded by the question: multiples of $10$, $10^a + 10^b + 1$ with
$a \ge b \ge 0$, $5 \cdot 10^a + 1$, and $10^a + 5$. -/
def IsExcluded (n : ℕ) : Prop :=
  (∃ k : ℕ, 0 < k ∧ n = 10 * k) ∨
  (∃ a b : ℕ, b ≤ a ∧ n = 10 ^ a + 10 ^ b + 1) ∨
  (∃ a : ℕ, n = 5 * 10 ^ a + 1) ∨
  (∃ a : ℕ, n = 10 ^ a + 5)

/-- Is there an integer $n > 375501$ outside the excluded families such that the decimal digits
of $n^2$ sum to $9$? -/
@[category research open, question, AMS 11]
theorem mathoverflow_461569 :
    ∃ n : ℕ, 375501 < n ∧ digitSum (n ^ 2) = 9 ∧ ¬ IsExcluded n := by
  sorry

/-- Are there only finitely many positive integers $n$ outside the excluded families such that
the decimal digits of $n^2$ sum to $9$? -/
@[category research open, question, AMS 11]
theorem mathoverflow_461569.variants.finite :
    {n : ℕ | 0 < n ∧ digitSum (n ^ 2) = 9 ∧ ¬ IsExcluded n}.Finite := by
  sorry

/-- Are there only finitely many positive integers $n$ not divisible by $10$ such that the
decimal digits of $n^2$ sum to $7$? -/
@[category research open, question, AMS 11]
theorem mathoverflow_461569.variants.digit_sum_seven :
    {n : ℕ | 0 < n ∧ ¬ 10 ∣ n ∧ digitSum (n ^ 2) = 7}.Finite := by
  sorry

end Mathoverflow461569
