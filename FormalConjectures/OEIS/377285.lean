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
# OEIS A377285

Let $q(n)$ denote the number of strict partitions of $n$ (A000009). The $k$-th forward difference 
is defined recursively as $\Delta^0 q(n) = q(n)$ and $\Delta^{k+1} q(n) = \Delta^k q(n+1) - \Delta^k q(n)$.
It is an open problem whether the 9th differences of $q(n)$ contain a zero.

*References:*
- [OEIS A377285](https://oeis.org/A377285)
- [OEIS A000009](https://oeis.org/A000009)
-/

@[expose] public section

namespace OeisA377285

/-- The number of strict partitions of $n$. -/
def q (n : ℕ) : ℕ :=
  ((Finset.Icc 1 n).powerset.filter (fun s => s.sum id = n)).card

/-- The $k$-th forward difference of the sequence $q$. -/
def diff : ℕ → ℕ → ℤ
  | 0, n     => (q n : ℤ)
  | k + 1, n => diff k (n + 1) - diff k n

/-- Conjecture: The 9th differences of strict partition numbers contain a zero. -/
@[category research open, question, AMS 11]
theorem exists_zero_in_ninth_diff : ∃ n : ℕ, diff 9 n = 0 := by sorry

@[category test, AMS 11]
theorem test_q_values : q 5 = 3 ∧ q 6 = 4 := by
  decide +kernel

end OeisA377285
