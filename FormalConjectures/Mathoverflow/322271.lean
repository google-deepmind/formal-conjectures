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
# Mathoverflow 322271: Parity conditions on ordered representations as sums of three squares

Zhi-Wei Sun conjectured in 2009 that every sufficiently large integer congruent to $1$ or $2$
modulo $4$ is a sum of three squares whose ordered nonnegative roots have a prescribed one of
the same parity as the integer.

*References:*
- [mathoverflow/322271](https://mathoverflow.net/questions/322271).
- Asked by [*Zhi-Wei Sun*](https://mathoverflow.net/users/124654/zhi-wei-sun).
-/

@[expose] public section

namespace Mathoverflow322271

/-- Every integer $n>14617$ with $n\equiv 1,2\pmod 4$ can be written as
$n=x_1^2+x_2^2+x_3^2$ with natural numbers $x_1\le x_2\le x_3$ and $x_1\equiv n\pmod 2$. -/
@[category research open, AMS 11]
theorem mathoverflow_322271 :
    ∀ n : ℕ, 14617 < n → (n % 4 = 1 ∨ n % 4 = 2) →
      ∃ x₁ x₂ x₃ : ℕ, x₁ ≤ x₂ ∧ x₂ ≤ x₃ ∧ n = x₁ ^ 2 + x₂ ^ 2 + x₃ ^ 2 ∧
        x₁ % 2 = n % 2 := by
  sorry

/-- Every integer $n>15618$ with $n\equiv 1,2\pmod 4$ can be written as
$n=x_1^2+x_2^2+x_3^2$ with natural numbers $x_1\le x_2\le x_3$ and $x_2\equiv n\pmod 2$. -/
@[category research open, AMS 11]
theorem mathoverflow_322271.variants.middle :
    ∀ n : ℕ, 15618 < n → (n % 4 = 1 ∨ n % 4 = 2) →
      ∃ x₁ x₂ x₃ : ℕ, x₁ ≤ x₂ ∧ x₂ ≤ x₃ ∧ n = x₁ ^ 2 + x₂ ^ 2 + x₃ ^ 2 ∧
        x₂ % 2 = n % 2 := by
  sorry

/-- Every integer $n>25582$ with $n\equiv 1,2\pmod 4$ can be written as
$n=x_1^2+x_2^2+x_3^2$ with natural numbers $x_1\le x_2\le x_3$ and $x_3\equiv n\pmod 2$. -/
@[category research open, AMS 11]
theorem mathoverflow_322271.variants.largest :
    ∀ n : ℕ, 25582 < n → (n % 4 = 1 ∨ n % 4 = 2) →
      ∃ x₁ x₂ x₃ : ℕ, x₁ ≤ x₂ ∧ x₂ ≤ x₃ ∧ n = x₁ ^ 2 + x₂ ^ 2 + x₃ ^ 2 ∧
        x₃ % 2 = n % 2 := by
  sorry

end Mathoverflow322271
