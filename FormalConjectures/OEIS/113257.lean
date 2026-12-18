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
# Ascending descending base exponent transform of squares

a n is $\sum_{i=1}^n (i^2)^((n-i+1)^2)$.

*References:*
- [A113257](https://oeis.org/A113257)
-/

@[expose] public section

namespace OeisA113257

/-- a n is the ascending descending base exponent transform of squares -/
def a (n : ℕ) : ℕ :=
  ∑ i ∈ Finset.Icc 1 n, (i ^ 2) ^ ((n - i + 1) ^ 2)

@[category test, AMS 11]
theorem a_1 : a 1 = 1 := by decide

@[category test, AMS 11]
theorem a_2 : a 2 = 5 := by decide

@[category test, AMS 11]
theorem a_3 : a 3 = 266 := by decide

@[category test, AMS 11]
theorem a_4 : a 4 = 268722 := by decide

@[category test, AMS 11]
theorem a_5 : a 5 = 4682453347 := by decide

def conjecture1.answer : Option ℕ := sorry

open scoped Classical in
/--
The smallest prime in this sequence is $a(2) = 5$. What is the next prime?
-/
@[category research open, question value, AMS 11]
theorem conjecture1 :
    conjecture1.answer =
      if ∃ n, 2 < n ∧ (a n).Prime then
        some (a (sInf {n : ℕ | 2 < n ∧ (a n).Prime}))
      else
        none := by
  sorry

def conjecture2.answer : Option ℕ := sorry

open scoped Classical in
/--
What is the first square value after 1?
-/
@[category research open, question value, AMS 11]
theorem conjecture2 :
    conjecture2.answer =
      if ∃ n, 1 < n ∧ IsSquare (a n) then
        some (a (sInf {n : ℕ | 1 < n ∧ IsSquare (a n)}))
      else
        none := by
  sorry

end OeisA113257
