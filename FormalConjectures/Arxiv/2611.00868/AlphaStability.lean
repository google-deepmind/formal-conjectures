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
# Alpha-stability of Boolean functions

For `0 ≤ ρ ≤ 1` the noise operator `T_ρ` sends a Boolean indicator `f` on the hypercube to the
function `T_ρ f (x) = E[f(Y) | X = x]`, where `Y` flips each coordinate of `X` independently with
probability `(1 - ρ) / 2`. The `α`-stability of `f` is `E[(T_ρ f) ^ α]`. A dictator attains
`M_α(ρ) = (((1 + ρ) / 2) ^ α + ((1 - ρ) / 2) ^ α) / 2`.

The `1/2`-stability conjecture says that for `1/2 ≤ α < 1` every balanced Boolean function has
`α`-stability at least `M_α(ρ)`; it strengthens a conjecture of Li and Médard. The paper's Theorem 1
proves it for `7/8 ≤ α < 1`. The `α`-stability conjecture of Li and Médard says that for
`1 < α < 2` the reverse inequality holds, and Theorem 1 also reports it as a consequence. Both the
result for `7/8 ≤ α < 1` and this consequence use Proposition 2 of the paper, which cites
Proposition 3.5 of an OpenAI report. Neither result has been formally checked, and the statement
for `1 < α < 2` is recorded here as open.

*Reference:* [arxiv/2611.00868](https://arxiv.org/abs/2611.00868)
**Noise Stability on the Hypercube: Order `7/8`**
by *Lei Yu*
-/

@[expose] public section

namespace Arxiv.«2611.00868»

/-- The noise operator `T_ρ` applied to the indicator of `f`, evaluated at `x`. -/
noncomputable def noiseOp {n : ℕ} (ρ : ℝ) (f : (Fin n → Bool) → Bool) (x : Fin n → Bool) : ℝ :=
  ∑ y : Fin n → Bool, (if f y then (1 : ℝ) else 0) *
    ∏ i, (if y i = x i then (1 + ρ) / 2 else (1 - ρ) / 2)

/-- The `α`-stability `E[(T_ρ f) ^ α]` of `f` for a uniform input. -/
noncomputable def stability {n : ℕ} (α ρ : ℝ) (f : (Fin n → Bool) → Bool) : ℝ :=
  (∑ x : Fin n → Bool, noiseOp ρ f x ^ α) / 2 ^ n

/-- The `α`-stability of a dictator. -/
noncomputable def dictatorStability (α ρ : ℝ) : ℝ :=
  (((1 + ρ) / 2) ^ α + ((1 - ρ) / 2) ^ α) / 2

/-- A Boolean function on the hypercube is balanced if it takes the value `true` on exactly half
of the points. -/
def Balanced {n : ℕ} (f : (Fin n → Bool) → Bool) : Prop :=
  2 * (Finset.univ.filter fun x => f x = true).card = 2 ^ n

/-- **The `1/2`-stability conjecture.** For `1/2 ≤ α < 1`, every balanced Boolean function has
`α`-stability at least that of a dictator. -/
@[category research open, AMS 60 94]
theorem half_stability_conjecture (n : ℕ) (f : (Fin n → Bool) → Bool) (hf : Balanced f)
    (α ρ : ℝ) (hα : 1 / 2 ≤ α ∧ α < 1) (hρ : 0 ≤ ρ ∧ ρ ≤ 1) :
    dictatorStability α ρ ≤ stability α ρ f := by
  sorry

/-- **The `α`-stability conjecture of Li and Médard.** For `1 < α < 2`, every balanced Boolean
function has `α`-stability at most that of a dictator. -/
@[category research open, AMS 60 94]
theorem alpha_stability_conjecture (n : ℕ) (f : (Fin n → Bool) → Bool) (hf : Balanced f)
    (α ρ : ℝ) (hα : 1 < α ∧ α < 2) (hρ : 0 ≤ ρ ∧ ρ ≤ 1) :
    stability α ρ f ≤ dictatorStability α ρ := by
  sorry

end Arxiv.«2611.00868»
