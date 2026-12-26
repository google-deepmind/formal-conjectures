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
# Mathoverflow 485166: Infinitely many cubes that are sums of two primes

The source defines a Goldbach number as an (even) number that is the sum of two prime numbers.
It asks whether there are infinitely many integer cubes that are Goldbach numbers.

*References:*
- [mathoverflow/485166](https://mathoverflow.net/questions/485166).
- Asked by [*Stanley Yao Xiao*](https://mathoverflow.net/users/10898/stanley-yao-xiao).
-/

@[expose] public section

namespace Mathoverflow485166

/-- Are there infinitely many cubes of integers that can be written as the sum of two primes? -/
@[category research open, question, AMS 11]
theorem mathoverflow_485166 :
    {m : ℕ | (∃ k : ℕ, m = k ^ 3) ∧
      ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ m = p + q}.Infinite := by
  sorry

/-- Are there infinitely many even cubes that can be written as the sum of two primes? -/
@[category research open, question, AMS 11]
theorem mathoverflow_485166.variants.even :
    {m : ℕ | Even m ∧ (∃ k : ℕ, m = k ^ 3) ∧
      ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ m = p + q}.Infinite := by
  sorry

end Mathoverflow485166
