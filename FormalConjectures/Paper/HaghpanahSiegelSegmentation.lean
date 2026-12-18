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
# Two-segment Pareto improvement

A multiproduct monopolist chooses a revenue-maximizing menu for each market segment.
A segmentation preserves the original distribution of consumer types. It improves on the
unsegmented market if no consumer loses surplus in their segment, some consumer gains
surplus, and the seller earns strictly more.

## References

* N. Haghpanah and R. Siegel, *Pareto-Improving Segmentation of Multiproduct Markets*,
  [Journal of Political Economy 131 (2023), 1546–1575](https://doi.org/10.1086/722932).
  See the [model in §III](https://nimahaghpanah.com/pdfs/segmentation.pdf#page=5) and the
  [two-segment question in §VI](https://nimahaghpanah.com/pdfs/segmentation.pdf#page=23).
-/

@[expose] public section

open Economics (lotteryUtility)
open scoped BigOperators NNReal

namespace HaghpanahSiegelSegmentation

/-- The values of $n$ consumer types for $m$ alternatives and the outside option `none`. -/
structure Environment (n m : ℕ) where
  /-- Each type's value for each alternative. -/
  value : Fin n → Option (Fin m) → ℝ
  /-- The outside option is worth zero to every type. -/
  value_none : ∀ t, value t none = 0
  /-- Every type has a unique value-maximizing alternative other than the outside option. -/
  exists_best : ∀ t, ∃ a : Fin m, ∀ b ≠ some a, value t b < value t (some a)

/-- A market is a distribution of consumer types. -/
abbrev Market (n : ℕ) := PMF (Fin n)

/-- Each report selects a lottery over alternatives and a nonnegative payment. -/
structure Mechanism (n m : ℕ) where
  /-- The lottery offered to each reported type. -/
  allocation : Fin n → PMF (Option (Fin m))
  /-- The price charged for the lottery offered to each reported type. -/
  payment : Fin n → ℝ≥0

variable {n m k : ℕ}

/-- A consumer of type `t` gets this expected utility from reporting `r`. -/
noncomputable def Mechanism.utility (M : Mechanism n m) (E : Environment n m)
    (t r : Fin n) : ℝ :=
  lotteryUtility (E.value t) (M.allocation r) (M.payment r : ℝ)

/-- Truthful reporting maximizes utility and gives at least the value of the outside option. -/
def Mechanism.IsAdmissible (M : Mechanism n m) (E : Environment n m) : Prop :=
  (∀ t r, M.utility E t r ≤ M.utility E t t) ∧ ∀ t, 0 ≤ M.utility E t t

/-- The seller's expected payment under the market's type distribution. -/
noncomputable def Mechanism.revenue (M : Mechanism n m) (f : Market n) : ℝ :=
  ∑ t, (f t).toReal * (M.payment t : ℝ)

/-- The set of all revenue-maximizing incentive-compatible, individually rational mechanisms
for a market. -/
def Environment.optimalMechanisms (E : Environment n m) (f : Market n) :
    Set (Mechanism n m) :=
  {M | M.IsAdmissible E ∧
    ∀ N : Mechanism n m, N.IsAdmissible E → N.revenue f ≤ M.revenue f}

/-- The seller makes the same selection at markets with identical sets of optimal mechanisms. -/
structure SelectionRule (E : Environment n m) where
  /-- The seller's choice of mechanism at each market. -/
  mechanism : Market n → Mechanism n m
  /-- The chosen mechanism maximizes revenue at that market. -/
  optimal : ∀ f, mechanism f ∈ E.optimalMechanisms f
  /-- The choice depends only on the set of optimal mechanisms. -/
  consistent : ∀ f g, E.optimalMechanisms f = E.optimalMechanisms g → mechanism f = mechanism g

/-- A type's surplus from the seller's selected mechanism in a market. -/
noncomputable def SelectionRule.surplus {E : Environment n m} (R : SelectionRule E)
    (f : Market n) (t : Fin n) : ℝ :=
  (R.mechanism f).utility E t t

/-- A market split into $k$ positive-weight segments whose type distributions average to
the original market. Segment labels may have the same type distribution. -/
structure Segmentation (f : Market n) (k : ℕ) where
  /-- The distribution of consumers across segments. -/
  weight : PMF (Fin k)
  /-- Every segment has positive mass. -/
  weight_full_support : weight.support = Set.univ
  /-- The distribution of consumer types in each segment. -/
  market : Fin k → Market n
  /-- The split preserves the overall mass of each type. -/
  average : ∀ t, (∑ s, weight s * market s t) = f t

/-- Every type in each segment weakly gains, some type in some segment strictly gains,
and the seller's total revenue strictly increases. -/
def Segmentation.IsParetoImproving {E : Environment n m} {f : Market n}
    (S : Segmentation f k) (R : SelectionRule E) : Prop :=
  (∀ s t, t ∈ (S.market s).support → R.surplus f t ≤ R.surplus (S.market s) t) ∧
    (∃ s t, t ∈ (S.market s).support ∧ R.surplus f t < R.surplus (S.market s) t) ∧
    (R.mechanism f).revenue f <
      ∑ s, (S.weight s).toReal * (R.mechanism (S.market s)).revenue (S.market s)

/-- If a market admits a Pareto-improving segmentation, must it admit one with just two
segments under the same selection rule for revenue-maximizing mechanisms? -/
@[category research open, question, AMS 91]
theorem pareto_improvement_by_two_segments (E : Environment n m) (R : SelectionRule E)
    (f : Market n) (h : ∃ k, ∃ S : Segmentation f k, S.IsParetoImproving R) :
    ∃ S : Segmentation f 2, S.IsParetoImproving R := by
  sorry

end HaghpanahSiegelSegmentation
