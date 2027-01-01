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
# Mathoverflow 513713

Are there infinitely many positive integers $n$ such that $n^2 + 1$ has an odd number of distinct
prime factors?

*References:*
- [mathoverflow/513713](https://mathoverflow.net/questions/513713)
-/

@[expose] public section

namespace Mathoverflow513713

/-- There are infinitely many positive integers $n$ such that $n^2 + 1$ has an odd number of
distinct prime factors. -/
@[category research open, question, AMS 11]
theorem mathoverflow_513713 :
    Set.Infinite {n : ℕ | 0 < n ∧ Odd (n ^ 2 + 1).primeFactors.card} := by
  sorry

end Mathoverflow513713
