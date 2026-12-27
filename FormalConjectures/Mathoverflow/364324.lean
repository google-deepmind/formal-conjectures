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
# Mathoverflow 364324: Greatest common divisors of floors of multiples of square roots

*References:*
- [mathoverflow/364324](https://mathoverflow.net/questions/364324).
- Asked by [*jack*](https://mathoverflow.net/users/70464/jack).
-/

@[expose] public section

namespace Mathoverflow364324

/-- Is it true that for every positive integer $m$ there are infinitely many positive integers
$n$ such that $\gcd(\lfloor n\sqrt{2}\rfloor, \lfloor n\sqrt{3}\rfloor) = m$? -/
@[category research open, question, AMS 11]
theorem mathoverflow_364324 :
    ∀ m : ℕ, 0 < m →
      {n : ℕ | 0 < n ∧
        Int.gcd ⌊(n : ℝ) * Real.sqrt 2⌋ ⌊(n : ℝ) * Real.sqrt 3⌋ = m}.Infinite := by
  sorry

end Mathoverflow364324
