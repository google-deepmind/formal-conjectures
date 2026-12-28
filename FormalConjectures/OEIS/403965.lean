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
# Partial sums of Bernoulli numbers weighted by primorials

*References:*
- [A403965](https://oeis.org/A403965)
-/

@[expose] public section

namespace OeisA403965

/-- Scale the sum by the primorial of $n$, using $B_1(0)=-1/2$. -/
def a (n : ℕ) : ℚ := (primorial n : ℚ) *
  ∑ k ∈ Finset.range n, (primorial k : ℚ) * bernoulli k

@[category test, AMS 11]
theorem a_0 : a 0 = 0 := by decide +kernel

@[category test, AMS 11]
theorem a_1 : a 1 = 1 := by decide +kernel

@[category test, AMS 11]
theorem a_2 : a 2 = 1 := by decide +kernel

@[category test, AMS 11]
theorem a_3 : a 3 = 5 := by decide +kernel

@[category test, AMS 11]
theorem a_4 : a 4 = 5 := by decide +kernel

/-- "Conjecture: a(n) is squarefree (n >= 1)." -/
@[category research open, AMS 11]
theorem squarefree_term (n : ℕ) (hn : 1 ≤ n) :
    ∃ z : ℤ, a n = (z : ℚ) ∧ Squarefree z.natAbs := by
  sorry

end OeisA403965
