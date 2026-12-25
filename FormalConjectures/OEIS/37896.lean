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
# Primes of the form $k^4 + 1$

OEIS A037896 lists the prime numbers of the form $k^4 + 1$ for $k \in \mathbb{N}$, starting with
$2, 17, 257, 1297, 65537, \dots$. As a special case of Bunyakovsky's conjecture, it is conjectured
that there are infinitely many such primes.

*References:*
- [A037896](https://oeis.org/A037896)
-/

@[expose] public section

namespace OeisA37896

@[category test, AMS 11]
theorem two_mem : Nat.Prime (1 ^ 4 + 1) := by
  norm_num

@[category test, AMS 11]
theorem seventeen_mem : Nat.Prime (2 ^ 4 + 1) := by
  norm_num

@[category test, AMS 11]
theorem two_fifty_seven_mem : Nat.Prime (4 ^ 4 + 1) := by
  norm_num

@[category test, AMS 11]
theorem twelve_ninety_seven_mem : Nat.Prime (6 ^ 4 + 1) := by
  norm_num

/--
Conjecture: There are infinitely many prime numbers of the form $k^4 + 1$ for $k \in \mathbb{N}$.
-/
@[category research open, AMS 11]
theorem conjecture : Set.Infinite {p : ℕ | p.Prime ∧ ∃ k : ℕ, p = k ^ 4 + 1} := by
  sorry

end OeisA37896
