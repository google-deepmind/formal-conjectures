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
# Primes of the form $j^2 + (j + 1)^2$

OEIS A027862 lists the prime numbers of the form $j^2 + (j + 1)^2$ (centered square primes),
starting with $5, 13, 41, 61, 113, \dots$. It is an open conjecture (a special case of
Bunyakovsky's conjecture) that there are infinitely many such primes.

*References:*
- [A027862](https://oeis.org/A027862)
- Daniel Shanks, *An analytic criterion for the existence of infinitely many primes of the form
  $\frac{1}{2}(n^2 + 1)$*, Illinois Journal of Mathematics, Vol. 8, No. 3, 1964, pp. 377–379.
-/

@[expose] public section

namespace OeisA27862

@[category test, AMS 11]
theorem five_mem : Nat.Prime (1 ^ 2 + (1 + 1) ^ 2) := by
  norm_num

@[category test, AMS 11]
theorem thirteen_mem : Nat.Prime (2 ^ 2 + (2 + 1) ^ 2) := by
  norm_num

@[category test, AMS 11]
theorem forty_one_mem : Nat.Prime (4 ^ 2 + (4 + 1) ^ 2) := by
  norm_num

@[category test, AMS 11]
theorem sixty_one_mem : Nat.Prime (5 ^ 2 + (5 + 1) ^ 2) := by
  norm_num

/--
Conjecture: There are infinitely many prime numbers of the form $j^2 + (j + 1)^2$ for
$j \in \mathbb{N}$.
-/
@[category research open, AMS 11]
theorem conjecture : Set.Infinite {p : ℕ | p.Prime ∧ ∃ j : ℕ, p = j ^ 2 + (j + 1) ^ 2} := by
  sorry

end OeisA27862
