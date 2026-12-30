/-
Copyright 2025 The Formal Conjectures Authors.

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
# Mathoverflow 282159

Is there a strictly increasing sequence of positive integers $c_1, c_2, c_3, \dots$ and an
integer constant $d$ such that
$$c_{n+1} = \frac{c_n (c_n + n + d)}{n}$$
for all $n \ge 1$? The source also mentions the variant in which the sequence starts at some
index $k > 1$.

*References:*
- [mathoverflow/282159](https://mathoverflow.net/questions/282159), asked by user
  [*Ilya Bogdanov*](https://mathoverflow.net/users/17581/ilya-bogdanov).
-/

@[expose] public section

namespace Mathoverflow282159

/-- Do there exist an integer $d$ and a strictly increasing sequence of positive integers satisfying
$c_{n+1} = c_n (c_n + n + d) / n$ for all $n \ge 1$? -/
@[category research open, question, AMS 11]
theorem mathoverflow_282159 :
    ∃ (d : ℤ) (c : ℕ → ℕ), (∀ (n : ℕ), 1 ≤ n → 0 < c n ∧ c n < c (n + 1)) ∧
      ∀ (n : ℕ), 1 ≤ n → (n : ℤ) * (c (n + 1) : ℤ) =
        (c n : ℤ) * ((c n : ℤ) + (n : ℤ) + d) := by
  sorry

/-- Does such a sequence exist if it is allowed to start at an arbitrary index $k > 1$? -/
@[category research open, question, AMS 11]
theorem mathoverflow_282159.variants.later_start :
    ∃ (k : ℕ) (d : ℤ) (c : ℕ → ℕ), 1 < k ∧ (∀ (n : ℕ), k ≤ n → 0 < c n ∧ c n < c (n + 1)) ∧
      ∀ (n : ℕ), k ≤ n → (n : ℤ) * (c (n + 1) : ℤ) =
        (c n : ℤ) * ((c n : ℤ) + (n : ℤ) + d) := by
  sorry

end Mathoverflow282159
