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
# OEIS A316312

Numbers $k$ such that the sum of the digits of the numbers $1, 2, \dots, k-1$ is divisible by $k$.
It is conjectured that if $k$ is a term in this sequence, then $100k$ is also a term.

*References:*
- [OEIS A316312](https://oeis.org/A316312)
-/

@[expose] public section

namespace OeisA316312

/-- The sum of the digits of $n$ in base 10. -/
def digitSum (n : Nat) : Nat := ((Nat.digits 10 n).sum)

/-- The sum of digit sums from 1 to $k-1$. -/
def S (k : Nat) : Nat := (Finset.Ico 1 k).sum digitSum

/--
Conjecture: If $k$ is a term of the sequence (i.e., $k \mid S(k)$),
then $100k$ is also a term of the sequence.
-/
@[category research open, AMS 11]
theorem hundred_mul_mem : ∀ k : Nat, 0 < k → k ∣ S k → 100 * k ∣ S (100 * k) := by
  sorry

end OeisA316312
