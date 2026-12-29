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
# Mathoverflow 514079

A variant of Euler's sum of powers conjecture.

The question asks: for every integer $n \ge 4$, does there exist a positive integer $b$ such
that for every integer $k$ with $2 < k < n$ there exist positive integers $a_1, \dots, a_k < b$
with $b^n = a_1^n + \cdots + a_k^n$?

The requirement that one $b$ works for all $k$ is no restriction: the question is equivalent to
the existence of such a representation separately for each $k$. For $n = 4$ the answer is yes.
The Lander–Parkin–Selfridge conjecture predicts that the answer is no for every $n \ge 5$.

*References:*
- [mathoverflow/514079](https://mathoverflow.net/questions/514079)
-/

@[expose] public section

namespace Mathoverflow514079

/--
For every integer $n \ge 4$, does there exist a positive integer $b$ such that, for every
integer $k$ with $2 < k < n$, there exist positive integers $a_1, \dots, a_k < b$ with
$b^n = a_1^n + \cdots + a_k^n$?
-/
@[category research open, question, AMS 11]
theorem mathoverflow_514079 :
    ∀ n : ℕ, 4 ≤ n → ∃ b : ℕ, 0 < b ∧ ∀ k : ℕ, 2 < k → k < n →
      ∃ a : Fin k → ℕ, (∀ i, 0 < a i ∧ a i < b) ∧ b ^ n = ∑ i, a i ^ n := by
  sorry

end Mathoverflow514079
