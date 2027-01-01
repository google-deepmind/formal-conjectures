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
# Polynomial menu size for revenue approximation

A single additive buyer has independent nonnegative item values. A menu entry consists of
item allocation probabilities and a nonnegative price. Menu size counts the distinct entries
other than taking nothing and paying nothing.

## References

* M. Babaioff, Y. A. Gonczarowski, and N. Nisan,
  [The menu-size complexity of revenue approximation](https://arxiv.org/abs/1604.06580v4),
  Open Problem 1.6 and Definitions 2.2–2.4.
-/

@[expose] public section

open Filter MeasureTheory Set Economics.AdditiveAuction
open scoped ENNReal

namespace Arxiv.«1604.06580»

/-- The report space $\mathbb{R}_+^m$. Item values may be unbounded. -/
def nonnegativeReports (m : ℕ) : Set (Fin m → ℝ) :=
  Ici 0

/-- An admissible mechanism is incentive-compatible and individually rational on the entire
report space. Its allocation and payment are measurable, and its prices are nonnegative. -/
def IsMenuMechanism {m : ℕ} (M : Mechanism m) : Prop :=
  M.IsFeasibleOn (nonnegativeReports m) ∧
    Measurable (fun x : nonnegativeReports m ↦ M.allocation x) ∧
    Measurable (fun x : nonnegativeReports m ↦ M.payment x) ∧
    ∀ x ∈ nonnegativeReports m, 0 ≤ M.payment x

/-- The distinct allocation and payment pairs offered by the mechanism, excluding the
zero allocation at zero price. -/
def menuEntries {m : ℕ} (M : Mechanism m) : Set ((Fin m → ℝ) × ℝ) :=
  ((fun x ↦ (M.allocation x, M.payment x)) '' nonnegativeReports m) \ {(0, 0)}

/-- Expected revenue under truthful reporting, allowing infinite expectation. -/
noncomputable def menuRevenue {m : ℕ} (M : Mechanism m) (μ : Measure (Fin m → ℝ)) : ℝ≥0∞ :=
  ∫⁻ x in nonnegativeReports m, ENNReal.ofReal (M.payment x) ∂μ

/-- The supremum of attainable revenues at menu-size cap $C$. Taking $C=\infty$ gives the
unrestricted benchmark. The supremum allows all utility-maximizing choices (Appendix B.2). -/
noncomputable def optimalRevenue {m : ℕ} (μ : Measure (Fin m → ℝ)) (C : ℕ∞) : ℝ≥0∞ :=
  ⨆ M : {M : Mechanism m // IsMenuMechanism M ∧ (menuEntries M).encard ≤ C}, menuRevenue M.1 μ

/-- **Open Problem 1.6 (polynomial bound).** For every fixed $0<\varepsilon<1$, does a menu
size polynomial in the number of items suffice to earn a fraction $1-\varepsilon$ of optimal
revenue, uniformly over independent nonnegative item values? -/
@[category research open, question, AMS 68 91]
theorem polynomial_menu_size :
    ∀ ε : ℝ, 0 < ε → ε < 1 →
      ∃ K d : ℕ, 0 < K ∧ ∀ᶠ m : ℕ in atTop,
        ∀ F : Fin m → ProbabilityMeasure ℝ, (∀ i, (F i : Measure ℝ) (Ici 0) = 1) →
          let μ : Measure (Fin m → ℝ) := ProbabilityMeasure.pi F
          ENNReal.ofReal (1 - ε) * optimalRevenue μ ⊤ ≤
            optimalRevenue μ (↑(K * m ^ d) : ℕ∞) := by
  sorry

end Arxiv.«1604.06580»
