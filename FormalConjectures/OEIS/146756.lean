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
# OEIS A146756

$a(n)$ is the smallest number expressible as the sum of $n$ distinct positive
$n$-th powers in exactly $n$ ways. It is not known if any terms exist in this
sequence beyond $n = 6$.

*References:*
- [OEIS A146756](https://oeis.org/A146756)
-/

@[expose] public section

namespace OeisA146756

/-- The number of ways to express `x` as a sum of `n` distinct positive `n`-th powers. -/
noncomputable def countRepresentations (x n : ℕ) : ℕ :=
  ((Finset.Icc 1 x).powerset.filter (fun S => S.card = n ∧ ∑ a ∈ S, a ^ n = x)).card

/-- 
Conjecture: There exist values of $n > 6$ such that there exists a number $x$ 
representable as a sum of $n$ distinct positive $n$-th powers in exactly $n$ ways.
-/
@[category research open, AMS 11]
theorem exists_beyond_six : ∃ n : ℕ, 6 < n ∧ ∃ x : ℕ, 0 < x ∧ countRepresentations x n = n := by
  sorry

end OeisA146756
