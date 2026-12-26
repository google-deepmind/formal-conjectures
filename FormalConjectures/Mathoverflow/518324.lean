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
# Mathoverflow 518324: Sums of binomial coefficients of equal powers

The question asks whether there exist an integer $n\ge3$ and positive integers $A,B,C,X,Y,Z$
with $A<X$, $B<Y$ and $C<Z$ such that
$\binom{X^n}{A^n}+\binom{Y^n}{B^n}=\binom{Z^n}{C^n}$.
As in the source, only binomial coefficients $\binom{i}{j}$ with $1\le j<i$ are considered.

*References:*
- [mathoverflow/518324](https://mathoverflow.net/questions/518324).
- Asked by [*tianyi_ye*](https://mathoverflow.net/users/600188/tianyi-ye).
-/

@[expose] public section

namespace Mathoverflow518324

/-- Is there an integer $n\ge3$ and positive integers $A<X$, $B<Y$, $C<Z$ such that
$\binom{X^n}{A^n}+\binom{Y^n}{B^n}=\binom{Z^n}{C^n}$? -/
@[category research open, question, AMS 11]
theorem mathoverflow_518324 :
    ∃ n A B C X Y Z : ℕ, 3 ≤ n ∧
      0 < A ∧ A < X ∧ 0 < B ∧ B < Y ∧ 0 < C ∧ C < Z ∧
      (X ^ n).choose (A ^ n) + (Y ^ n).choose (B ^ n) = (Z ^ n).choose (C ^ n) := by
  sorry

end Mathoverflow518324
