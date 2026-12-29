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
# Mathoverflow 497117

The author conjectures that
$$\lfloor 1.5^n\rfloor>\frac{3^n+1.5^n}{2^n}-1$$
for every integer $n>1$. Equivalently, $1-\{(3/2)^n\}>(3/4)^n$. As noted in the answer,
Mahler (1957) proved that this inequality has only finitely many counterexamples.

*References:*
- [mathoverflow/497117](https://mathoverflow.net/questions/497117), asked by user
  [*Lhachimi*](https://mathoverflow.net/users/557463/lhachimi).
-/

@[expose] public section

namespace Mathoverflow497117

/-- For every integer $n>1$, $\lfloor 1.5^n\rfloor>(3^n+1.5^n)/2^n-1$. -/
@[category research open, AMS 11]
theorem mathoverflow_497117 :
    ∀ n : ℕ, 1 < n →
      (⌊(3 / 2 : ℝ) ^ n⌋ : ℝ) >
        ((3 : ℝ) ^ n + (3 / 2 : ℝ) ^ n) / (2 : ℝ) ^ n - 1 := by
  sorry

end Mathoverflow497117
