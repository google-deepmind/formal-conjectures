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
# Sums of two to five prime powers

Julius Stricker, *On the Representation of Integers as Sums of Limited Prime Powers*.

*References:*
- [arXiv:2508.01686v1, Conjecture 1](https://arxiv.org/pdf/2508.01686v1#page=1)
-/

@[expose] public section

namespace Arxiv.«2508.01686»

/--
Stricker's Conjecture 1: every integer $n>23$ is the sum of between two and
five prime powers, each with exponent at least two. Repetitions are allowed.
-/
@[category research open, AMS 11]
theorem limited_prime_powers (n : ℕ) (hn : 23 < n) :
    ∃ m : ℕ, 2 ≤ m ∧ m ≤ 5 ∧ ∃ p k : Fin m → ℕ,
      (∀ i, (p i).Prime ∧ 2 ≤ k i) ∧ ∑ i, p i ^ k i = n := by
  sorry

end Arxiv.«2508.01686»
