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
# Unordered Goldbach partitions

For each positive integer $n$, the sequence $a(n)$ counts the unordered representations of $2n$
as a sum of two primes. Equal summands are allowed.

*References:*
- [A045917](https://oeis.org/A045917)
- [A023036](https://oeis.org/A023036)
-/

@[expose] public section

namespace OeisA45917

/-- Count each partition of $2n$ by its smaller prime summand $p \leq n$. -/
def a (n : ℕ) : ℕ :=
  ((Finset.range (n + 1)).filter fun p => p.Prime ∧ (2 * n - p).Prime).card

@[category test, AMS 11]
theorem a_1 : a 1 = 0 := by decide

@[category test, AMS 11]
theorem a_2 : a 2 = 1 := by decide

@[category test, AMS 11]
theorem a_5 : a 5 = 2 := by decide

@[category test, AMS 11]
theorem a_11 : a 11 = 3 := by decide

@[category test, AMS 11]
theorem a_17 : a 17 = 4 := by decide

/--
"Conjecture: For all m >= 0, there exists at least one possible value of n such that a(n) = m."
- Ahmad J. Masad, January 6, 2018, [A045917](https://oeis.org/A045917).
-/
@[category research open, AMS 11]
theorem every_count_occurs : ∀ m : ℕ, ∃ n ≥ 1, a n = m := by
  sorry

end OeisA45917
