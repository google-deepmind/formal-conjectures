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
# Mathoverflow 514251

Write $T(a, h)$ for the tetration of $a$ to height $h$, that is, a power tower of $h$ copies of
$a$, evaluated from the top. For integers $a, b \ge 2$, consider primes of the form
$T(a, b) + T(b, a)$ or $T(a, b) - T(b, a)$. The known examples are
$$ T(2, 3) + T(3, 2) = 16 + 27 = 43, \qquad T(3, 2) - T(2, 3) = 27 - 16 = 11. $$
Are there any other such primes?

*References:*
- [mathoverflow/514251](https://mathoverflow.net/questions/514251), asked by user
  [*Marco Ripà*](https://mathoverflow.net/users/481829/marco-rip%c3%a0).
-/

@[expose] public section

namespace Mathoverflow514251

/-- The tetration $T(a, h)$: a power tower of $h$ copies of $a$, evaluated from the top.
Height $0$ is defined to be $1$. This is Mathlib's `hyperoperation 4 a h`. -/
def tetration (a h : ℕ) : ℕ :=
  hyperoperation 4 a h

/-- The known examples $43$ and $11$. -/
@[category test, AMS 11]
theorem known_examples :
    tetration 2 3 + tetration 3 2 = 43 ∧
      tetration 3 2 - tetration 2 3 = 11 := by
  norm_num [tetration, hyperoperation]

/-- Are there any primes of the form $T(a, b) + T(b, a)$ or $T(a, b) - T(b, a)$ with
$a, b \ge 2$ other than $43$ and $11$? Natural number subtraction gives $0$ when the difference
is negative, and $0$ is not prime; swapping the two inputs covers both orders of subtraction. -/
@[category research open, question, AMS 11]
theorem mathoverflow_514251 :
    ∃ a b : ℕ, 2 ≤ a ∧ 2 ≤ b ∧
      (((tetration a b + tetration b a).Prime ∧ tetration a b + tetration b a ≠ 43) ∨
        ((tetration a b - tetration b a).Prime ∧ tetration a b - tetration b a ≠ 11)) := by
  sorry

end Mathoverflow514251
