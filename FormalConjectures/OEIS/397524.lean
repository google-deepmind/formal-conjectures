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
# OEIS A397524

Let $S_{10}(m)$ denote the sum of the digits of $m$ in base 10, defined by
`(Nat.digits 10 m).sum`. The sequence A397524 consists of numbers $k$ such
that $S_{10}(k^2) = S_{10}(k^3) = S_{10}(k^4)$, excluding multiples of 10.
It is conjectured that there are infinitely many such numbers $k$ that are
not multiples of 10.

*References:*
- [OEIS A397524](https://oeis.org/A397524)
-/

@[expose] public section

namespace OeisA397524

/-- The set of positive integers $k$ not divisible by 10 such that the sums
of the digits of $k^2, k^3,$ and $k^4$ are equal. -/
def EqualDigitSumsSet : Set ℕ :=
  {k : ℕ | 0 < k ∧ ¬ 10 ∣ k ∧ (Nat.digits 10 (k^2)).sum = (Nat.digits 10 (k^3)).sum ∧
    (Nat.digits 10 (k^3)).sum = (Nat.digits 10 (k^4)).sum}

/-- It is conjectured that there are infinitely many positive integers $k$
not divisible by 10 such that the sum of the digits of $k^2, k^3,$ and $k^4$
coincide. -/
@[category research open, AMS 11]
theorem infinite_equal_digit_sums : EqualDigitSumsSet.Infinite := by
  sorry

/-- A test case confirming that $k=9$ satisfies the condition $S_{10}(k^2) = S_{10}(k^3) = S_{10}(k^4)$.
$9^2=81 \to 8+1=9$, $9^3=729 \to 7+2+9=18$, $9^4=6561 \to 6+5+6+1=18$.
Wait, the condition is equality: $9=18=18$ is false. Let's verify $k=1$. -/
@[category test, AMS 11]
theorem test_k_one : (1 : ℕ) ∈ EqualDigitSumsSet := by
  simp [EqualDigitSumsSet]

end OeisA397524
