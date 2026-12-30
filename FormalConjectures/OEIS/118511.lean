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
# OEIS A118511

Let $f(n) = \text{rev}(n) + 1$, where $\text{rev}(n)$ is the integer obtained by reversing the
decimal digits of $n$. It is conjectured that for every $n > 0$, the sequence defined by
iterating $f$ eventually enters a cycle of length 9.

*References:*
- [OEIS A118511](https://oeis.org/A118511)
-/

@[expose] public section

namespace OeisA118511

/-- Reverses the decimal digits of a natural number. -/
def rev (n : ℕ) : ℕ := Nat.ofDigits 10 (Nat.digits 10 n).reverse

/-- The map $f(n) = \text{rev}(n) + 1$. -/
def f (n : ℕ) : ℕ := rev n + 1

/-- Conjecture that every starting value $n > 0$ reaches a cycle of length 9. -/
@[category research open, AMS 11 37]
theorem oeis_a118511 :
    ∀ n : ℕ, 0 < n → ∃ i : ℕ,
      (f^[i + 9] n = f^[i] n) ∧
      ∀ d : ℕ, 0 < d → d < 9 → (f^[i + d] n ≠ f^[i] n) := by
  sorry

/-- One step from $1$ gives $2$. -/
@[category test, AMS 11 37]
theorem test_f_one : f 1 = 2 := by
  norm_num [f, rev, Nat.ofDigits]

end OeisA118511
