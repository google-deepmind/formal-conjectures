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
# Powerfree sums of proper divisors

*Reference:* [arXiv:2106.14953](https://arxiv.org/abs/2106.14953)
**Powerfree sums of proper divisors**
by *Paul Pollack, Akash Singha Roy*
-/

@[expose] public section

namespace Arxiv.«2106.14953»

/-- A natural number `n` is `k`-free if no integer `m > 1` has `m ^ k ∣ n`. -/
def IsKFree (k n : ℕ) : Prop := ∀ m : ℕ, 1 < m → ¬ m ^ k ∣ n

/-- The sum of the proper divisors of `n`. -/
def aliquot (n : ℕ) : ℕ := ∑ d ∈ n.properDivisors, d

/-- **Conjecture 1.1** (Pollack–Singha Roy), cases `k = 2` and `k = 3`. For `k = 2` or `k = 3`,
the number `n` is `k`-free if and only if `s(n)` is `k`-free, on a set of natural density `1`,
where `s(n)` is the sum of the proper divisors of `n`. -/
@[category research open, AMS 11]
theorem powerfree_iff_aliquot_powerfree_of_two_three (k : ℕ) (hk : k = 2 ∨ k = 3) :
    {n : ℕ | IsKFree k n ↔ IsKFree k (aliquot n)}.HasDensity 1 := by
  sorry

/-- **Theorem** (Pollack–Singha Roy). The equivalence of Conjecture 1.1 holds on a set of
natural density `1` for every `k ≥ 4`. -/
@[category research solved, AMS 11]
theorem powerfree_iff_aliquot_powerfree_of_four_le (k : ℕ) (hk : 4 ≤ k) :
    {n : ℕ | IsKFree k n ↔ IsKFree k (aliquot n)}.HasDensity 1 := by
  sorry

end Arxiv.«2106.14953»
