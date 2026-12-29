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
# OEIS A403966

$a(n) = n\# \sum_{k=0}^{n-1} k\# \, B_k(1)$, where $k\#$ is the primorial and $B_k(x)$ is the
$k$-th Bernoulli polynomial, so that $B_1(1) = \frac{1}{2}$.

*References:*
- [OEIS A403966](https://oeis.org/A403966)
-/

@[expose] public section

open Polynomial

namespace OeisA403966

/--
The sequence $a(n) = n\# \sum_{k=0}^{n-1} k\# \, B_k(1)$, as a rational number.
-/
def a (n : ℕ) : ℚ :=
  (primorial n : ℚ) * ∑ k ∈ Finset.range n, (primorial k : ℚ) * bernoulli' k

/-- $a(7) = 493$. -/
@[category test, AMS 11]
theorem a_seven : a 7 = 493 := by
  have b5 : bernoulli' 5 = 0 := by
    rw [bernoulli'_def]; norm_num [Finset.sum_range_succ, Finset.sum_range_zero, Nat.choose]
  have b6 : bernoulli' 6 = 1 / 42 := by
    rw [bernoulli'_def]; norm_num [Finset.sum_range_succ, Finset.sum_range_zero, Nat.choose, b5]
  have hp : ∀ m ∈ Finset.range 8, primorial m =
      ∏ p ∈ Finset.range (m + 1) with p.Prime, p := fun _ _ => rfl
  norm_num [a, hp, Finset.sum_range_succ, Finset.prod_filter, Finset.prod_range_succ,
    bernoulli'_zero, bernoulli'_one, bernoulli'_two, bernoulli'_three, bernoulli'_four, b5, b6]

/-- Conjecture: $a(n)$ is a squarefree integer for every $n \ge 7$. -/
@[category research open, AMS 11]
theorem squarefree_term (n : ℕ) (hn : 7 ≤ n) :
    ∃ z : ℤ, a n = (z : ℚ) ∧ Squarefree z.natAbs := by
  sorry

end OeisA403966
