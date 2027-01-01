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
# The Lorentz Lattice Gas Model

Imported verbatim from [cmu-l3/reuF2F](https://github.com/cmu-l3/reuF2F) (MIT License, CMU L3 Lab, [arXiv:2610.27046](https://arxiv.org/abs/2610.27046)).

Author: Benjamin Coate.
Origin: [Oregon State University REU
2008](https://sites.science.oregonstate.edu/math_reu/proceedings/2008.html).
Reference: B. Coate, *The Lorentz Lattice Gas Model*, Oregon State University Research
Experiences for Undergraduates Proceedings (2008), 37--48.
-/

@[expose] public section

noncomputable section

namespace REUF2F.Coate2008Lorentz
open MeasureTheory Filter
open scoped Topology

/-- The position and outgoing velocity of the northward light ray (Sections 1--2). One uniform
coordinate per vertex fixes its mirror for all visits (below `p / 2` NW, then NE up to `p`,
else vacant), and the origin's mirror acts only on later arrivals. -/
def ray (p : ℝ) (u : ℤ × ℤ → unitInterval) :
    ℕ → (ℤ × ℤ) × (ℤ × ℤ)
  | 0 => ((0, 0), (0, 1))
  | t + 1 =>
      let s := ray p u t
      let x : ℤ × ℤ := (s.1.1 + s.2.1, s.1.2 + s.2.2)
      let v : ℤ × ℤ :=
        if (u x : ℝ) < p / 2 then (-s.2.2, -s.2.1)
        else if (u x : ℝ) < p then (s.2.2, s.2.1)
        else s.2
      (x, v)

/-- **Conjecture 4.2** (p. 47). Above every density lower bound in `(0, 1)` there is a nonempty
open interval on which the probability of reaching the boundary of a growing centered odd
square tends to zero.

Radius `r` means side length `2 * r + 1`; the event is boundary hitting at any time, not
finite-time escape or return to the origin. The domain of `α` follows pp. 42--43. -/
@[category research open, AMS 60 82]
theorem recurrence_intervals (α : ℝ) (hpos : 0 < α) (hlt : α < 1) :
    ∃ p₁ p₂ : ℝ, α ≤ p₁ ∧ p₁ < p₂ ∧ p₂ ≤ 1 ∧
      ∀ p : ℝ, p₁ < p → p < p₂ →
        Tendsto (fun r : ℕ ↦
          (Measure.infinitePi (fun _ : ℤ × ℤ ↦ (volume : Measure unitInterval)))
            {u | ∃ t : ℕ, max (ray p u t).1.1.natAbs (ray p u t).1.2.natAbs = r}) atTop (𝓝 0) := by
  sorry

end REUF2F.Coate2008Lorentz
