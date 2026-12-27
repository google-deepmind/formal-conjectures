/-
Copyright 2025 The Formal Conjectures Authors.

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
# Erdős Problem 936

*References:*
- [erdosproblems.com/936](https://www.erdosproblems.com/936)
- [Cr20] P. A. CrowdMath, [Applications of the abc conjecture to powerful numbers](https://arxiv.org/abs/2005.07321).
- [CuPa16] D. Cushing and J. E. Pascoe, [Powerful numbers and the ABC-conjecture](https://arxiv.org/abs/1611.01192).
-/

@[expose] public section

open Filter Nat

namespace Erdos936

/--
The predicate that `a n` is only powerful for finitely many `n`.
-/
def EventuallyNotPowerful (a : ℕ → ℕ) : Prop := atTop.Eventually (fun n => ¬ (a n).Powerful)

/-- Is $2^n + 1$ powerful for finitely many $n$? -/
@[category research open, question, AMS 11]
theorem erdos_936.variants.two_pow_add_one :
   EventuallyNotPowerful (2 ^ · + 1) := by
  sorry

/-- Is $2^n - 1$ powerful for finitely many $n$? -/
@[category research open, question, AMS 11]
theorem erdos_936.variants.two_pow_sub_one :
   EventuallyNotPowerful (2 ^ · - 1) := by
  sorry

/-- Is $n! + 1$ powerful for finitely many $n$? -/
@[category research open, question, AMS 11]
theorem erdos_936.variants.factorial_add_one :
   EventuallyNotPowerful (·! + 1) := by
  sorry

/-- Is $n! - 1$ powerful for finitely many $n$? -/
@[category research open, question, AMS 11]
theorem erdos_936.variants.factorial_sub_one :
   EventuallyNotPowerful (·! - 1) := by
  sorry

/--
Assuming the $abc$ conjecture, CrowdMath [Cr20] proved that $2^n - 1$ is powerful for
only finitely many $n$. See `AbcCond.Erdos936.erdos_936_two_pow_sub_one_of_abc` in the
linked project's `Derivations.lean`.
-/
@[category research solved, AMS 11, formal_proof using lean4 at
  "https://palomar-registry.org/entry.html?id=PALOMAR-2026-12-15-000038&version=1"]
theorem erdos_936.variants.two_pow_sub_one_of_abc
    (habc : ∀ ε : ℝ, 0 < ε → ∃ K : ℝ, ∀ (a b c : ℕ), 0 < a → 0 < b → 0 < c →
      ({a, b, c} : Set ℕ).Pairwise Nat.Coprime → a + b = c →
      (c : ℝ) < K * (((a * b * c).primeFactors.prod id : ℕ) : ℝ) ^ (1 + ε)) :
    EventuallyNotPowerful (2 ^ · - 1) := by
  sorry

/--
Assuming the $abc$ conjecture, Cushing and Pascoe [CuPa16] proved that $n! + 1$ is powerful for
only finitely many $n$. See `AbcCond.Erdos936.erdos_936_factorial_add_one_of_abc` in the
linked project's `Derivations.lean`.
-/
@[category research solved, AMS 11, formal_proof using lean4 at
  "https://palomar-registry.org/entry.html?id=PALOMAR-2026-12-15-000038&version=1"]
theorem erdos_936.variants.factorial_add_one_of_abc
    (habc : ∀ ε : ℝ, 0 < ε → ∃ K : ℝ, ∀ (a b c : ℕ), 0 < a → 0 < b → 0 < c →
      ({a, b, c} : Set ℕ).Pairwise Nat.Coprime → a + b = c →
      (c : ℝ) < K * (((a * b * c).primeFactors.prod id : ℕ) : ℝ) ^ (1 + ε)) :
    EventuallyNotPowerful (·! + 1) := by
  sorry

/--
Assuming the $abc$ conjecture, Cushing and Pascoe [CuPa16] proved that $n! - 1$ is powerful for
only finitely many $n$. See `AbcCond.Erdos936.erdos_936_factorial_sub_one_of_abc` in the
linked project's `Derivations.lean`.
-/
@[category research solved, AMS 11, formal_proof using lean4 at
  "https://palomar-registry.org/entry.html?id=PALOMAR-2026-12-15-000038&version=1"]
theorem erdos_936.variants.factorial_sub_one_of_abc
    (habc : ∀ ε : ℝ, 0 < ε → ∃ K : ℝ, ∀ (a b c : ℕ), 0 < a → 0 < b → 0 < c →
      ({a, b, c} : Set ℕ).Pairwise Nat.Coprime → a + b = c →
      (c : ℝ) < K * (((a * b * c).primeFactors.prod id : ℕ) : ℝ) ^ (1 + ε)) :
    EventuallyNotPowerful (·! - 1) := by
  sorry

end Erdos936
