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
# Primes of the form $n^2 + n + 1$

OEIS A002383 lists the primes of the form $n^2 + n + 1$, beginning with
$3, 7, 13, 31, 43, 73, \dots$. Equivalently, these are the primes $p$ for which $4p - 3$ is a
square. It is not known whether there are infinitely many such primes. The same question is a
special case of Bunyakovsky's conjecture.

*References:*
- [A002383](https://oeis.org/A002383)
- [A002384](https://oeis.org/A002384)
-/

@[expose] public section

namespace OeisA2383

@[category test, AMS 11]
theorem three_mem : Nat.Prime (1 ^ 2 + 1 + 1) := by
  norm_num

@[category test, AMS 11]
theorem seven_mem : Nat.Prime (2 ^ 2 + 2 + 1) := by
  norm_num

@[category test, AMS 11]
theorem thirteen_mem : Nat.Prime (3 ^ 2 + 3 + 1) := by
  norm_num

@[category test, AMS 11]
theorem thirty_one_mem : Nat.Prime (5 ^ 2 + 5 + 1) := by
  norm_num

/--
Conjecture: there are infinitely many primes of the form $n^2 + n + 1$.
-/
@[category research open, AMS 11]
theorem conjecture : Set.Infinite {p : ℕ | p.Prime ∧ ∃ n : ℕ, p = n ^ 2 + n + 1} := by
  sorry

end OeisA2383
