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
# Mathoverflow 435628

There are infinitely many positive integers $k$ such that the closed interval $[k, k + 99]$
contains between $2$ and $23$ prime numbers.

This is the conjecture stated in the source and in its title. It does not fix the number of
primes: by the pigeonhole principle, it is equivalent to the existence of some
$m \in \{2, \dots, 23\}$ for which infinitely many such intervals contain exactly $m$ primes.
As the source notes, any single case of Polignac's conjecture for a prime gap of at most $98$
would imply it.

*References:*
- [mathoverflow/435628](https://mathoverflow.net/questions/435628), asked by user
  [*Marco Ripà*](https://mathoverflow.net/users/481829/marco-rip%c3%a0).
-/

@[expose] public section

namespace Mathoverflow435628

/-- The number of primes in the closed interval $[k, k + 99]$. -/
def primesInInterval (k : ℕ) : ℕ :=
  ((Finset.Icc k (k + 99)).filter Nat.Prime).card

/-- There are infinitely many positive integers $k$ such that $[k, k + 99]$ contains between
$2$ and $23$ primes. -/
@[category research open, AMS 11]
theorem mathoverflow_435628 :
    {k : ℕ | 0 < k ∧ 2 ≤ primesInInterval k ∧ primesInInterval k ≤ 23}.Infinite := by
  sorry

end Mathoverflow435628
