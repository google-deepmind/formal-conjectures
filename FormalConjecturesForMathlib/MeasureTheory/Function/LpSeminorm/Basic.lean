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

public import Mathlib.MeasureTheory.Function.LpSeminorm.Basic

@[expose] public section

/-!
# Constant functions in $L^p$ on spaces of infinite measure

For $0 < p < \infty$, a nonzero constant function is not in $L^p(\mu)$ when $\mu$ has infinite total
mass.
-/

open scoped ENNReal

namespace MeasureTheory

variable {α E : Type*} {m : MeasurableSpace α} {μ : Measure α} [NormedAddCommGroup E]

/-- A nonzero constant is not in $L^p(\mu)$ for $0 < p < \infty$ if $\mu$ has infinite mass. -/
theorem not_memLp_const {p : ℝ≥0∞} {c : E} (hp_ne_zero : p ≠ 0) (hp_ne_top : p ≠ ∞)
    (hμ : μ Set.univ = ∞) (hc : c ≠ 0) : ¬ MemLp (fun _ : α => c) p μ := by
  rw [memLp_const_iff hp_ne_zero hp_ne_top]
  simp [hc, hμ]

end MeasureTheory
