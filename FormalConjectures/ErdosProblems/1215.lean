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
# Erdős Problem 1215

*References:*
- [erdosproblems.com/1215](https://www.erdosproblems.com/1215)
- [Co52] Cohen, *Modulus of an analytic function*. Amer. Math. Monthly (1952), 704-705.
- [Ma53] Mac Lane, S., *On a conjecture of Erdős, Herzog, and Piranian*. Michigan Math. J.
  (1953/54), 147-148.
- [EHP55] Erdős, P., Herzog, F. and Piranian, G., *Polynomials whose zeros lie on the unit
  circle*. Duke Math. J. (1955), 347-351.

A problem of Erdős, Herzog and Piranian: does there exist a universal constant $C$ such that
for every polynomial $P$ with $P(0) = 1$ whose roots all lie on the unit circle, the set
$\{z : \lvert P(z)\rvert < 1\}$ contains a path from $0$ to the unit circle of length at most
$C$? Cohen [Co52] proved that such a path always exists; Mac Lane [Ma53] answered the length
question in the negative.
-/

@[expose] public section

open MeasureTheory
open scoped ENNReal

namespace Erdos1215

/-- A polynomial with constant term $1$ whose roots all lie on the unit circle. -/
def Admissible (P : Polynomial ℂ) : Prop :=
  P.eval 0 = 1 ∧ ∀ z : ℂ, P.eval z = 0 → ‖z‖ = 1

/-- A path `γ : ℝ → ℂ` inside the region $\{z : \lvert P(z)\rvert < 1\}$ that joins `0` to the
unit circle: `γ 0 = 0`, `‖γ 1‖ = 1`, and `‖P(γ t)‖ < 1` throughout. -/
def IsAdmissiblePath (P : Polynomial ℂ) (γ : ℝ → ℂ) : Prop :=
  Continuous γ ∧ γ 0 = 0 ∧ ‖γ 1‖ = 1 ∧ ∀ t : ℝ, ‖P.eval (γ t)‖ < 1

/-- Does there exist a constant $C$ such that for every polynomial $P$ with $P(0) = 1$ whose
roots all lie on the unit circle, there is a path in $\{z : \lvert P(z)\rvert < 1\}$ joining $0$
to the unit circle whose length is at most $C$? Mac Lane [Ma53] answered this in the negative. -/
@[category research solved, question, AMS 30]
theorem erdos_1215 :
    ¬ ∃ C : ℝ, 0 ≤ C ∧ ∀ P : Polynomial ℂ, Admissible P →
      ∃ γ : ℝ → ℂ, IsAdmissiblePath P γ ∧
        eVariationOn γ (Set.Icc 0 1) ≤ ENNReal.ofReal C := by
  sorry

/-- Cohen [Co52] proved that for every such polynomial a path in $\{z : \lvert P(z)\rvert < 1\}$
joining $0$ to the unit circle always exists, with no bound on its length. -/
@[category research solved, AMS 30]
theorem erdos_1215.variants.cohen (P : Polynomial ℂ) (hP : Admissible P) :
    ∃ γ : ℝ → ℂ, IsAdmissiblePath P γ := by
  sorry

end Erdos1215
