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
# Erdős Problem 784

*Reference:* [erdosproblems.com/784](https://www.erdosproblems.com/784)

Let `C > 0` and let `n` be large. If `A ⊆ {1, …, n}` satisfies `∑_{a ∈ A} 1 / a ≤ C`, is there a
`c`, possibly depending on `C`, such that the set of `m ≤ n` which are divisible by no element of
`A` has size at least `n / (log n) ^ c`?

The problem is recorded as solved on erdosproblems.com; this file formalises the statement only.
-/

open Filter

@[expose] public section

namespace Erdos784

/-- The set of `m` in `{1, …, n}` that are not divisible by any element of `A`. -/
def notDivisibleBy (n : ℕ) (A : Finset ℕ) : Finset ℕ :=
  (Finset.Icc 1 n).filter fun m => ∀ a ∈ A, ¬ a ∣ m

/-- **Erdős Problem 784**: for every `C > 0` there is `c > 0` such that, for all sufficiently large
`n`, every `A ⊆ {1, …, n}` with `∑_{a ∈ A} 1 / a ≤ C` leaves at least `n / (log n) ^ c` values
`m ≤ n` undivided by all elements of `A`. -/
@[category research solved, AMS 5 11]
theorem erdos_784 (C : ℝ) (hC : 0 < C) :
    ∃ c : ℝ, 0 < c ∧ ∀ᶠ n : ℕ in atTop, ∀ A : Finset ℕ,
      (∀ a ∈ A, 1 ≤ a ∧ a ≤ n) →
      (∑ a ∈ A, (1 : ℝ) / (a : ℝ)) ≤ C →
      (n : ℝ) / (Real.log (n : ℝ)) ^ c ≤ ((notDivisibleBy n A).card : ℝ) := by
  sorry

end Erdos784
