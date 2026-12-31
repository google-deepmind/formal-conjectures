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
# Kepler–Bouwkamp constant

*References:*
* [Wikipedia](https://en.wikipedia.org/wiki/Kepler%E2%80%93Bouwkamp_constant)
* [OEIS A085365](https://oeis.org/A085365)
-/

@[expose] public section

open Filter Real
open scoped Topology

namespace KeplerBouwkampConstant

/-- Is the Kepler–Bouwkamp constant $\prod_{k \ge 3} \cos(\pi / k)$ irrational? The constant is the
limit of the partial products $\prod_{k = 3}^{N} \cos(\pi / k)$. -/
@[category research open, question, AMS 11]
theorem kepler_bouwkamp_irrational :
    ∀ c : ℝ, Tendsto (fun N : ℕ ↦ ∏ k ∈ Finset.Icc 3 N, cos (π / k)) atTop (𝓝 c) →
      Irrational c := by
  sorry

end KeplerBouwkampConstant
