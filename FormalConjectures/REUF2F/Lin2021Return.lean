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
# Return Probabilities of Skip-Free Random Walks

Imported verbatim from [cmu-l3/reuF2F](https://github.com/cmu-l3/reuF2F) (MIT License, CMU L3 Lab, [arXiv:2610.27046](https://arxiv.org/abs/2610.27046)).

Author: Andrew Lin.
Origin: [Caltech SURF 2021](https://web.stanford.edu/~lindrew/SURFreport.pdf).
Reference: A. Lin, *Return Probabilities of Skip-Free Random Walks*, SURF report, 2021.
-/

@[expose] public section

noncomputable section

namespace REUF2F.Lin2021Return
/-- **Problem 4**. For the infinite-line skip-free random walk with allowed jumps
`-1, 0, …, k - 1`, if `p_1, …, p_k ≤ 1 / (k + 1)`, then `p_{k+1}` is at most one of the first
`k` return probabilities. -/
@[category research open, AMS 60]
theorem problem_4_infinite_line_skip_free_return_probability
    {k : ℕ} (hk : 0 < k) (a : Fin (k + 1) → ℝ)
    (ha_nonneg : ∀ j, 0 ≤ a j) (ha_sum : ∑ j, a j = 1) :
    let p : ℕ → ℝ := fun n ↦
      ∑ path : Fin n → Fin (k + 1),
        if (∑ t, ((path t : ℤ) - 1)) = 0 then ∏ t, a (path t) else 0
    (∀ i ∈ Finset.Icc 1 k, p i ≤ 1 / ((k : ℝ) + 1)) →
      ∃ m ∈ Finset.Icc 1 k, p (k + 1) ≤ p m := by sorry

end REUF2F.Lin2021Return
