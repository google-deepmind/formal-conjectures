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
# Sub-Fibonacci behavior in numerical semigroup enumeration

Imported verbatim from [cmu-l3/reuF2F](https://github.com/cmu-l3/reuF2F) (MIT License, CMU L3 Lab, [arXiv:2610.27046](https://arxiv.org/abs/2610.27046)).

Author: Daniel G. Zhu.
Origin: [University of Minnesota Duluth REU 2020](https://www.d.umn.edu/~jgallian/progbib.html).
Reference: D. G. Zhu, *Sub-Fibonacci behavior in numerical semigroup enumeration*,
arXiv:2202.05755v3, 2023.
-/

@[expose] public section

noncomputable section

namespace REUF2F.Zhu2023Sub
open scoped Topology

/-- Kunz words: positive integer words satisfying both one-indexed Kunz inequalities
(Definition 3.2). -/
def IsKunz (w : List ℕ) : Prop :=
  (∀ a ∈ w, 0 < a) ∧
  ∀ i j : ℕ, 1 ≤ i → i ≤ w.length → 1 ≤ j → j ≤ w.length →
    (i + j ≤ w.length →
      w.getD (i + j - 1) 0 ≤ w.getD (i - 1) 0 + w.getD (j - 1) 0) ∧
    (w.length + 1 < i + j →
      w.getD (i + j - w.length - 2) 0 ≤ w.getD (i - 1) 0 + w.getD (j - 1) 0 + 1)

/-- **Conjecture 7.3(a)-(c)**. Deep numerical semigroups and stressed Kunz words have the
proposed exponential rate, successive-count ratio, and polynomial correction. -/
@[category research open, AMS 11 20]
theorem conjecture_7_3 (ρ : ℝ) (hρ : 0 < ρ)
    (hroot : ρ ^ 6 - ρ ^ 3 - 2 * ρ ^ 2 - 2 * ρ - 1 = 0) :
    let counts : Bool → ℕ → ℕ := fun stressed g ↦
      {w : List ℕ | IsKunz w ∧ w.sum = g ∧
        if stressed then (∀ a ∈ w, a ≤ 3) ∧ w.getLast? = some 3
        else ∃ a ∈ w, 4 ≤ a}.ncard
    (∀ stressed : Bool, Filter.Tendsto
      (fun g : ℕ ↦ (counts stressed g : ℝ) ^ (1 / (g : ℝ)))
      Filter.atTop (𝓝 ρ)) ∧
    (∀ stressed : Bool, Filter.Tendsto
      (fun g : ℕ ↦ (counts stressed (g + 1) : ℝ) / (counts stressed g : ℝ))
      Filter.atTop (𝓝 ρ)) ∧
    (∀ stressed : Bool, ∃ α : ℝ, Filter.Tendsto
      (fun g : ℕ ↦ (Real.log (counts stressed g) - (g : ℝ) * Real.log ρ) /
        Real.log g) Filter.atTop (𝓝 α)) := by
  sorry

end REUF2F.Zhu2023Sub
