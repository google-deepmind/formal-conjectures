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

public import Mathlib.Probability.ProbabilityMassFunction.Monad

/-!
# Quasilinear utility over finite lotteries

For a buyer who is quasilinear in money, a lottery's utility is the expected
value of its outcome minus the expected payment.
-/

@[expose] public section

open scoped BigOperators

namespace Economics

/-- Expected utility from a lottery over finitely many outcomes and an expected payment. -/
noncomputable def lotteryUtility {α : Type*} [Fintype α] (v : α → ℝ) (q : PMF α) (p : ℝ) : ℝ :=
  (∑ a, (q a).toReal * v a) - p

/-- With a deterministic outcome, expected utility is the value of that outcome minus payment. -/
@[simp] theorem lotteryUtility_pure {α : Type*} [Fintype α] (v : α → ℝ) (a : α) (p : ℝ) :
    lotteryUtility v (PMF.pure a) p = v a - p := by
  classical
  unfold lotteryUtility
  rw [Finset.sum_eq_single a]
  · simp [PMF.pure_apply]
  · intro b _ hb
    simp [PMF.pure_apply, hb]
  · simp

end Economics
