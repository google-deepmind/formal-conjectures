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
# On Gaps in the Closures of Images of Divisor Functions

Imported verbatim from [cmu-l3/reuF2F](https://github.com/cmu-l3/reuF2F) (MIT License, CMU L3 Lab, [arXiv:2610.27046](https://arxiv.org/abs/2610.27046)).

Authors: Niven Achenjang and Aaron Berger.
Origin: [University of Minnesota Duluth REU 2018](https://www.d.umn.edu/~jgallian/progbib.html).
Reference: N. Achenjang and A. Berger, *On gaps in the closures of images of divisor functions*,
Int. J. Number Theory **15** (2019), no. 5, 1023-1036.
-/

@[expose] public section

namespace REUF2F.Achenjang2019Gaps
/-- **Conjecture 7.2** (Divisor Function Monotonicity). The number of connected
components of the closure of the negative-power divisor-sum range is nondecreasing
as the real parameter `r > 1` increases. -/
@[category research open, AMS 11 54]
theorem conjecture_7_2 :
    let σ : ℝ → ℕ+ → ℝ := fun r n ↦
      ∑ d ∈ (n : ℕ).divisors, (d : ℝ) ^ (-r)
    MonotoneOn
      (fun r : ℝ ↦ Nat.card (ConnectedComponents (closure (Set.range (σ r)))))
      (Set.Ioi 1) := by
  sorry

end REUF2F.Achenjang2019Gaps
