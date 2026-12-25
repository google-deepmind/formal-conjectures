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
# Centered triangular primes

A *centered triangular number* is a number of the form $3n(n - 1)/2 + 1$. OEIS A125602 lists the
centered triangular numbers that are prime, beginning with $19, 31, 109, 199, 409, \dots$.
It is an open question whether infinitely many centered triangular numbers are prime. This would
follow from Bunyakovsky's conjecture.

*References:*
- [A125602](https://oeis.org/A125602)
- [A005448](https://oeis.org/A005448)
-/

@[expose] public section

namespace OeisA125602

/-- $p$ is a centered triangular prime if $p$ is prime and $2p = 3n(n - 1) + 2$ for some $n$. -/
def IsCenteredTriangularPrime (p : ℕ) : Prop :=
  p.Prime ∧ ∃ n : ℕ, 2 * p = 3 * n * (n - 1) + 2

@[category test, AMS 11]
theorem nineteen_mem : IsCenteredTriangularPrime 19 := by
  refine ⟨by norm_num, 4, by norm_num⟩

@[category test, AMS 11]
theorem thirty_one_mem : IsCenteredTriangularPrime 31 := by
  refine ⟨by norm_num, 5, by norm_num⟩

@[category test, AMS 11]
theorem one_hundred_nine_mem : IsCenteredTriangularPrime 109 := by
  refine ⟨by norm_num, 9, by norm_num⟩

/--
Conjecture: there are infinitely many centered triangular primes.
-/
@[category research open, AMS 11]
theorem conjecture : Set.Infinite {p : ℕ | IsCenteredTriangularPrime p} := by
  sorry

end OeisA125602
