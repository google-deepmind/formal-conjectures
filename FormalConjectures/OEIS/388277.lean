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
# Divisor counts and the numerator of the abundancy index

List the positive odd integers $k$ for which the divisor count of $2k$ is at least
the numerator of $\sigma(2k)/(2k)$ in lowest terms, where $\sigma$ sums all positive divisors.

*References:*
- [A388277](https://oeis.org/A388277)
-/

@[expose] public section

namespace OeisA388277

/-- Cancel the greatest common divisor to compute the numerator of the reduced fraction. -/
def A (k : ℕ) : Prop :=
  k % 2 = 1 ∧
    let s := (2 * k).divisors.sum id
    s / s.gcd (2 * k) ≤ (2 * k).divisors.card

@[category test, AMS 11]
theorem a_1 : A 3 := by unfold A; decide +kernel

@[category test, AMS 11]
theorem a_2 : A 117 := by unfold A; decide +kernel

@[category test, AMS 11]
theorem a_3 : A 135 := by unfold A; decide +kernel

@[category test, AMS 11]
theorem a_4 : A 585 := by unfold A; decide +kernel

@[category test, AMS 11]
theorem a_5 : A 819 := by unfold A; decide +kernel

/--
"Conjecture: All terms are multiples of $3$."
-/
@[category research open, AMS 11]
theorem three_dvd : ∀ k : ℕ, A k → 3 ∣ k := by
  sorry

end OeisA388277
