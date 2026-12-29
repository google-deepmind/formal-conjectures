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
# Mathoverflow 519803: An increasing greedy sequence of primes differing by powers of two

Let $a(1)=2$, and for $n>1$ let $a(n)$ be the least prime $p>a(n-1)$ such that
$p+2^{n-1}$ is also prime. This is OEIS A371065. The question is whether the sequence can be
continued indefinitely.

*References:*
- [mathoverflow/519803](https://mathoverflow.net/questions/519803).
- Asked by [*Ahmad Jamil Ahmad Masad*](https://mathoverflow.net/users/113991).
- [OEIS A371065](https://oeis.org/A371065).
-/

@[expose] public section

namespace Mathoverflow519803

/-- The function $a$ follows OEIS A371065 at every positive index: $a(1)=2$, and $a(n)$ is the
least prime strictly greater than $a(n-1)$ for which $a(n)+2^{n-1}$ is prime. -/
def IsSequence (a : ℕ → ℕ) : Prop :=
  a 1 = 2 ∧ ∀ n : ℕ, 1 < n →
    IsLeast {p : ℕ | p.Prime ∧ a (n - 1) < p ∧ (p + 2 ^ (n - 1)).Prime} (a n)

/-- Is OEIS A371065 infinite, that is, does the greedy construction continue for every index? -/
@[category research open, question, AMS 11]
theorem mathoverflow_519803 : ∃ a : ℕ → ℕ, IsSequence a := by
  sorry

end Mathoverflow519803
