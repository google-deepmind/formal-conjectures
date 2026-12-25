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
# Star primes

A *star number* is a centered dodecagonal number, of the form $6n(n - 1) + 1$. A *star prime* is
a star number that is prime. OEIS A083577 lists the star primes, beginning with
$13, 37, 73, 181, 337, \dots$. It is an open question whether there are infinitely many star
primes. This would follow from Bunyakovsky's conjecture.

*References:*
- [A083577](https://oeis.org/A083577)
- [Wikipedia](https://en.wikipedia.org/wiki/Star_number)
-/

@[expose] public section

namespace OeisA83577

/-- $p$ is a star prime if $p$ is prime and $p = 6n(n - 1) + 1$ for some $n$. -/
def IsStarPrime (p : ℕ) : Prop :=
  p.Prime ∧ ∃ n : ℕ, p = 6 * n * (n - 1) + 1

@[category test, AMS 11]
theorem thirteen_mem : IsStarPrime 13 := by
  refine ⟨by norm_num, 2, by norm_num⟩

@[category test, AMS 11]
theorem thirty_seven_mem : IsStarPrime 37 := by
  refine ⟨by norm_num, 3, by norm_num⟩

@[category test, AMS 11]
theorem seventy_three_mem : IsStarPrime 73 := by
  refine ⟨by norm_num, 4, by norm_num⟩

/--
Conjecture: there are infinitely many star primes.
-/
@[category research open, AMS 11]
theorem conjecture : Set.Infinite {p : ℕ | IsStarPrime p} := by
  sorry

end OeisA83577
