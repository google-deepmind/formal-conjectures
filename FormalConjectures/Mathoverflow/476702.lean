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
# Mathoverflow 476702

Define $A(n) = \sum_{k=1}^n k!$. It is conjectured that for $n > 3$, if $p$ is the largest
prime divisor of $A(n)$, then the $p$-adic valuation of $A(n)$ is 1.

*References:*
- [mathoverflow/476702](https://mathoverflow.net/questions/476702), asked by user
  [*user21616*](https://mathoverflow.net/users/21616/user21616).
-/

@[expose] public section

namespace Mathoverflow476702

/-- The sum of factorials $A(n) = \sum_{k=1}^n k!$. -/
def A (n : ℕ) : ℕ := (List.range n).map (fun k => Nat.factorial (k + 1)) |>.sum

/-- Conjecture: For $n > 3$, let $p$ be the largest prime factor of $A(n)$.
Then the $p$-adic valuation of $A(n)$ is equal to 1. -/
@[category research open, AMS 11]
theorem mathoverflow_476702 :
    ∀ n : ℕ, n > 3 →
      let p := Nat.maxPrimeFac (A n)
      (A n).factorization p = 1 := by
  sorry

end Mathoverflow476702
