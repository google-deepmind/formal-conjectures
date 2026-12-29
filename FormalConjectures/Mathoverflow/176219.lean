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
# Mathoverflow 176219

Suppose $p$ and $q$ are two primes at an even distance $k$. Must there exist a different pair
of primes, using entirely different numbers, that are also at distance $k$?
The primes need not be consecutive. It is open whether there is an even distance that is
realized by exactly one pair of primes.

*References:*
- [mathoverflow/176219](https://mathoverflow.net/questions/176219)
-/

@[expose] public section

namespace Mathoverflow176219

/-- If two primes are at an even distance $k$, then some other pair of primes, disjoint from the
first pair, is also at distance $k$. -/
@[category research open, question, AMS 11]
theorem mathoverflow_176219 :
    ∀ p q : ℕ, p.Prime → q.Prime → p < q → Even (q - p) →
      ∃ p' q' : ℕ, p'.Prime ∧ q'.Prime ∧ p' < q' ∧ q' - p' = q - p ∧
        p' ≠ p ∧ p' ≠ q ∧ q' ≠ p ∧ q' ≠ q := by
  sorry

/-- $3$ and $5$ are at distance $2$, and $11$ and $13$ are a disjoint pair at distance $2$. -/
@[category test, AMS 11]
theorem example_three_five :
    ∃ p' q' : ℕ, p'.Prime ∧ q'.Prime ∧ p' < q' ∧ q' - p' = 5 - 3 ∧
      p' ≠ 3 ∧ p' ≠ 5 ∧ q' ≠ 3 ∧ q' ≠ 5 :=
  ⟨11, 13, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num,
    by norm_num, by norm_num⟩

end Mathoverflow176219
