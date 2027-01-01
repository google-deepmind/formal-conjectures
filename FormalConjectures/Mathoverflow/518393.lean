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
# Mathoverflow 518393

Is every even number $n \geq 4$ the sum of a prime and a prime power? That is, does
$n = p_1 + p_2^a$ hold for primes $p_1, p_2$ and some integer $a \geq 1$?
This is a weakening of Goldbach's conjecture, which is the case $a = 1$.

*References:*
- [mathoverflow/518393](https://mathoverflow.net/questions/518393)
-/

@[expose] public section

namespace Mathoverflow518393

/-- Every even $n \geq 4$ is the sum of a prime and a positive power of a prime. -/
@[category research open, question, AMS 11]
theorem mathoverflow_518393 :
    ∀ n : ℕ, Even n → 4 ≤ n →
      ∃ p₁ p₂ a : ℕ, p₁.Prime ∧ p₂.Prime ∧ 1 ≤ a ∧ n = p₁ + p₂ ^ a := by
  sorry

/-- $14 = 5 + 3^2$. -/
@[category test, AMS 11]
theorem example_fourteen : ∃ p₁ p₂ a : ℕ, p₁.Prime ∧ p₂.Prime ∧ 1 ≤ a ∧ 14 = p₁ + p₂ ^ a :=
  ⟨5, 3, 2, by norm_num, by norm_num, by norm_num, by norm_num⟩

end Mathoverflow518393
