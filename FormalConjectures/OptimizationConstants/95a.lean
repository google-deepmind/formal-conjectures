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
# Tao's Optimization Constant 95a / Schrijver--Seymour--Winkler ring loading constant

`C95a` is the infimum of all `α` such that, for every `m ≥ 1` and all reals `u i, v i ≥ 0`
with `u i + v i ≤ 1`, one can choose `z i ∈ {v i, -u i}` so that every cyclic cut has
imbalance at most `α`. This is the constant `β` of Schrijver, Seymour and Winkler.

The known range is `9/8 ≤ C95a ≤ 19/14`.

*References:*
- [Tao's Optimization Constant 95a](https://teorth.github.io/optimizationproblems/constants/95a.html)
- [SSW1998] Schrijver, A., Seymour, P., Winkler, P., *The ring loading problem*,
  SIAM J. Discrete Math. 11 (1998).
- [S2016] Skutella, M., *A note on the ring loading problem*, SIAM J. Discrete Math. 30
  (2016).
- [Mak2026] Maks23, *Problem 61 (Ring Loading): new lower bound `C ≥ 9/8`*, issue #12 of the
  AlphaEvolve problem repository (2026), unrefereed.
-/

@[expose] public section

namespace Constant95a

/-- The partial sum `∑_{i < k} z i`. -/
def prefixSum {m : ℕ} (z : Fin m → ℝ) (k : ℕ) : ℝ :=
  ∑ i ∈ Finset.univ.filter (fun i : Fin m => (i : ℕ) < k), z i

/-- **Tao's Optimization Constant 95a / Schrijver--Seymour--Winkler constant**: the infimum
of the imbalance bound `α` over all choices of `z i ∈ {v i, -u i}` for inputs with
`u i, v i ≥ 0` and `u i + v i ≤ 1`. -/
@[optimization_constant "95a"]
noncomputable def C95 : ℝ :=
  sInf {α : ℝ | ∀ (m : ℕ) (u v : Fin m → ℝ),
    (∀ i, 0 ≤ u i) → (∀ i, 0 ≤ v i) → (∀ i, u i + v i ≤ 1) →
    ∃ z : Fin m → ℝ,
      (∀ i, z i = v i ∨ z i = -u i) ∧
      ∀ k : ℕ, |2 * prefixSum z k - ∑ i, z i| ≤ α}

/-- The lower bound `9/8` of [Mak2026] (an exact certificate with `m = 14`). The earlier
bounds `101/100` [SSW1998] and `47/42` are recorded in the docstring of the constant. -/
@[category research solved, AMS 68 90]
theorem c95_lower_bound : 9 / 8 ≤ C95 := by
  sorry

/-- The upper bound `19/14` of Skutella [S2016]. -/
@[category research solved, AMS 68 90]
theorem c95_upper_bound : C95 ≤ 19 / 14 := by
  sorry

def c95_eq.answer : ℝ := sorry

/-- What is the exact value of the Schrijver--Seymour--Winkler constant? The known range is
`9/8 ≤ C95 ≤ 19/14`. -/
@[category research open, question value, AMS 68 90]
theorem c95_eq : C95 = c95_eq.answer := by
  sorry

end Constant95a
