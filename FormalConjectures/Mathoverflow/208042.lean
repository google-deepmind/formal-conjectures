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
# Mathoverflow 208042: Cubes that are not sums of three positive cubes

This file asks whether there are infinitely many positive integers $N$ such that $N^3$ is not a
sum of three positive cubes, and the stronger variant asking for infinitely many such primes $N$.

The complementary set, of $N$ whose cube is a sum of three positive cubes, is infinite; see
OEIS A023042.

*References:*
- [mathoverflow/208042](https://mathoverflow.net/questions/208042).
- [OEIS A023042](https://oeis.org/A023042).
-/

@[expose] public section

namespace Mathoverflow208042

/-- Are there infinitely many positive integers $N$ such that $N^3$ is not $a^3 + b^3 + c^3$ for
any positive integers $a$, $b$, $c$? -/
@[category research open, question, AMS 11]
theorem mathoverflow_208042 :
    {N : ℕ | 0 < N ∧
      ¬ ∃ a b c : ℕ, 0 < a ∧ 0 < b ∧ 0 < c ∧
        a ^ 3 + b ^ 3 + c ^ 3 = N ^ 3}.Infinite := by
  sorry

/-- Are there infinitely many primes $N$ such that $N^3$ is not a sum of three positive cubes? -/
@[category research open, question, AMS 11]
theorem mathoverflow_208042.variants.prime :
    {N : ℕ | N.Prime ∧
      ¬ ∃ a b c : ℕ, 0 < a ∧ 0 < b ∧ 0 < c ∧
        a ^ 3 + b ^ 3 + c ^ 3 = N ^ 3}.Infinite := by
  sorry

end Mathoverflow208042
