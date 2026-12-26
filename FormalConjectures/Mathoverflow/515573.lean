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
# Mathoverflow 515573

Let $\varphi$ be Euler's totient function. Is every sufficiently large positive integer $N$
the sum of two distinct positive integers $a$ and $b$ with $\varphi(a)=\varphi(b)$?

*References:*
- [mathoverflow/515573](https://mathoverflow.net/questions/515573), asked by user
  [*tianyi_ye*](https://mathoverflow.net/users/600188/tianyi-ye).
-/

@[expose] public section

namespace Mathoverflow515573

/-- Does there exist $N_0$ such that every $N\ge N_0$ is the sum of two distinct positive
integers with the same Euler totient? -/
@[category research open, question, AMS 11]
theorem mathoverflow_515573 :
    ∃ N₀ : ℕ, 0 < N₀ ∧ ∀ N : ℕ, N₀ ≤ N →
      ∃ a b : ℕ, 0 < a ∧ a < b ∧ a + b = N ∧ Nat.totient a = Nat.totient b := by
  sorry

/-- The integer $10=4+6$ is a sum of two distinct positive integers with equal totients. -/
@[category test, AMS 11]
theorem mathoverflow_515573.test_ten :
    0 < 4 ∧ 4 < 6 ∧ 4 + 6 = 10 ∧ Nat.totient 4 = Nat.totient 6 := by
  decide

end Mathoverflow515573
