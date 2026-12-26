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
# Fast mixing of Glauber dynamics in the Sherrington–Kirkpatrick model

Problem 15 of Randomstrasse 101 asks whether Glauber dynamics mixes in polynomial time
throughout the high-temperature regime of the Sherrington–Kirkpatrick model with an
arbitrary external field.

*References:*
- [Randomstrasse 101, Problem 15](https://randomstrasse101.math.ethz.ch/posts/SKModel-Glauber/).
- [Bandeira et al., *Randomstrasse101: Open Problems of 2024*](https://arxiv.org/abs/2504.20539).
-/

@[expose] public section

noncomputable section

namespace SherringtonKirkpatrickGlauber

open MeasureTheory ProbabilityTheory Filter Topology

/-- The spin $+1$ or $-1$ encoded by a Boolean. -/
def spin (b : Bool) : ℝ := if b then 1 else -1

/-- A symmetric coupling matrix with zero diagonal, obtained from independent standard
Gaussians by scaling off-diagonal entries by $1/\sqrt n$. -/
def coupling {n : ℕ} (g : Fin n → Fin n → ℝ) : Matrix (Fin n) (Fin n) ℝ :=
  fun i j =>
    if i < j then g i j / Real.sqrt n
    else if j < i then g j i / Real.sqrt n
    else 0

/-- The Gibbs distribution
$\mu(x) \propto \exp\bigl(\frac12 x^{\mathsf T}(\beta W)x + h^{\mathsf T}x\bigr)$. -/
def gibbs {n : ℕ} (β : ℝ) (W : Matrix (Fin n) (Fin n) ℝ) (h : Fin n → ℝ)
    (x : Fin n → Bool) : ℝ :=
  let weight := fun y : Fin n → Bool =>
    Real.exp ((1 / 2) * ∑ i, ∑ j, spin (y i) * (β * W i j) * spin (y j) +
      ∑ i, h i * spin (y i))
  weight x / ∑ y, weight y

/-- One step of Glauber dynamics: choose a coordinate uniformly and resample its spin
from the conditional Gibbs distribution given all other coordinates. -/
def glauber {n : ℕ} (μ : (Fin n → Bool) → ℝ) :
    Matrix (Fin n → Bool) (Fin n → Bool) ℝ :=
  fun x y => (1 / (n : ℝ)) * ∑ i : Fin n,
    if y = x then μ x / (μ x + μ (Function.update x i (!x i)))
    else if y = Function.update x i (!x i) then
      μ y / (μ x + μ (Function.update x i (!x i)))
    else 0

/-- After $t$ steps, Glauber dynamics is within total variation distance $\varepsilon$
of $\mu$ from every starting configuration. -/
def IsMixed {n : ℕ} (μ : (Fin n → Bool) → ℝ) (t : ℕ) (ε : ℝ) : Prop :=
  ∀ x, (1 / 2) * ∑ y, |(glauber μ ^ t) x y - μ y| ≤ ε

/--
**Randomstrasse 101, Open Problem 15.** Consider the Sherrington–Kirkpatrick model with an
arbitrary external field. Does Glauber dynamics mix in polynomial time, with high probability
over the disorder, for every inverse temperature $0 < \beta < 1$?

The external field may depend arbitrarily on the number of spins, but not on the disorder.
-/
@[category research open, question, AMS 60 68 82]
theorem glauber_fast_mixing :
    ∀ β : ℝ, 0 < β → β < 1 →
      ∀ h : (n : ℕ) → Fin n → ℝ, ∀ ε : ℝ, 0 < ε → ε < 1 →
        ∃ C K : ℕ, Tendsto (fun n : ℕ =>
          (Measure.pi fun _ : Fin n => Measure.pi fun _ : Fin n => gaussianReal 0 1)
            {g | IsMixed (gibbs β (coupling g) (h n)) (C * (n + 1) ^ K) ε})
          atTop (𝓝 1) := by
  sorry

end SherringtonKirkpatrickGlauber
