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
# OEIS A366703

This sequence contains quadruples $(a, b, c, d)$ such that $a^4 + b^4 = c^4 + d^4$
with $a < c < d < b$ and $a, b, c, d$ being prime numbers. It is unknown whether
there are infinitely many such quadruples.

*References:*
- [OEIS A366703](https://oeis.org/A366703)
-/

@[expose] public section

namespace OeisA366703

/-- The set of quadruples of prime numbers $(a, b, c, d)$ satisfying $a^4 + b^4 = c^4 + d^4$
and $a < c < d < b$ is infinite. -/
@[category research open, AMS 11]
theorem infinite_prime_fourth_power_quadruples :
    {t : ℕ × ℕ × ℕ × ℕ |
      let (a, rest) := t
      let (b, c, d) := rest
      a.Prime ∧ b.Prime ∧ c.Prime ∧ d.Prime ∧
      a < c ∧ c < d ∧ d < b ∧
      a^4 + b^4 = c^4 + d^4}.Infinite := by
  sorry

end OeisA366703
