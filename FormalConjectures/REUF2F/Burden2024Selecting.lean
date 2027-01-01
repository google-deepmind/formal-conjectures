/-
Copyright 2027 The Formal Conjectures Authors.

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
# Selecting balls from urns with partial replacement rules

Imported verbatim from [cmu-l3/reuF2F](https://github.com/cmu-l3/reuF2F) (MIT License, CMU L3 Lab, [arXiv:2610.27046](https://arxiv.org/abs/2610.27046)).

Authors: Julian Burden, Chandramauli Chakraborty, Qizhou Fang, Lisa Lin,
Nasser Malibari, Sammi Matoush, Isaiah Milbank, Zahan Parekh, Martin Prado,
Rachael Ren, Qizhao Rong, Maximiliano Sanchez Garza, Eli Sun, Enrique Trevino,
and Daisuke Yamada.
Origin: [Polymath Jr. 2021](https://geometrynyc.wixsite.com/polymathreu/results2021).
Reference: J. Burden, C. Chakraborty, Q. Fang, L. Lin, N. Malibari, S. Matoush, I. Milbank,
Z. Parekh, M. Prado, R. Ren, Q. Rong, M. Sanchez Garza, E. Sun, E. Trevino, and D. Yamada,
*Selecting balls from urns with partial replacement rules*, PUMP J. Undergrad. Res. **7** (2024),
285-298.
-/

@[expose] public section

noncomputable section

namespace REUF2F.Burden2024Selecting
open scoped Topology

/-- The expected number `E(n, R, W)` of white draws, where white balls are removed and red balls
returned, via the zero-draw initial value and recurrence (1) (Section 1). -/
def expectedWhite : ℕ → ℕ → ℕ → ℝ
  | 0, _, _ => 0
  | n + 1, R, W =>
      (W : ℝ) / ((R : ℝ) + W) * (1 + expectedWhite n R (W - 1)) +
        (R : ℝ) / ((R : ℝ) + W) * expectedWhite n R W

/-- **Conjecture 4.1** (p. 293). The diagonal expectation ratio is nonincreasing and converges to
the proposed sharp constant.

`W(1)` is specified as the positive root of `ω * exp ω = 1`. A November 2025 online argument
addresses only the limit, not the monotonicity. -/
@[category research open, AMS 60]
theorem conjecture_4_1 :
    AntitoneOn (fun n : ℕ ↦ expectedWhite n n n / ((n : ℝ) / 2)) (Set.Ici 1) ∧
      ∃ ω > (0 : ℝ), ω * Real.exp ω = 1 ∧
        Filter.Tendsto (fun n : ℕ ↦ expectedWhite n n n / ((n : ℝ) / 2)) Filter.atTop
          (𝓝 (2 - 2 * Real.exp (-ω))) := by
  sorry

end REUF2F.Burden2024Selecting
