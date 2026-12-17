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
# The two-thirds revenue guarantee for pricing with information disclosure

An initially uninformed buyer wants at most one product. The seller commits to posted prices
and a policy that sends the buyer a private signal about her values. With fixed prices,
signals that lead to the same purchase decision can be pooled. The resulting signals
recommend a product or no purchase.

## References

* Y. Cai, Y. Li, and J. Wu, *Multi-Dimensional Screening with Endogenous Information
  Disclosure*, [model and Definition 1](https://arxiv.org/html/2502.17809v3#S2) and the
  [two-thirds conjecture in §6](https://arxiv.org/html/2502.17809v3#S6).
  Appendix A.5 represents recommendations by measures that sum to the prior.
-/

@[expose] public section

open MeasureTheory Set
open scoped BigOperators NNReal

namespace Arxiv.«2502.17809»

/-- A vector of nonnegative values for the products. -/
abbrev Valuation (m : ℕ) := Fin m → ℝ≥0

/-- The value of allocating the buyer's favorite product, with value zero if there are none. -/
def bestProductValue {m : ℕ} (v : Valuation m) : ℝ :=
  ↑(Finset.univ.sup v)

/-- First-best expected welfare from always allocating the buyer's favorite product. -/
noncomputable def firstBestWelfare {m : ℕ} (F : ProbabilityMeasure (Valuation m)) : ℝ :=
  ∫ v, bestProductValue v ∂(F : Measure (Valuation m))

/-- A fixed price for each product and the joint measure of values and each recommendation.
The recommendation `none` means no purchase, and `some i` means buy product $i$. -/
structure PricingPolicy (m : ℕ) where
  /-- The posted prices, common to all signals. -/
  price : Fin m → ℝ≥0
  /-- The subprobability measure of values assigned to each signal by a feasible policy. -/
  recommendation : Option (Fin m) → Measure (Valuation m)

/-- The posterior expected utility of choice $a$ given recommendation $s$, multiplied by the
probability of $s$. No purchase gives zero utility. A zero-probability signal imposes no
restriction. -/
noncomputable def PricingPolicy.weightedUtility {m : ℕ} (P : PricingPolicy m)
    (s a : Option (Fin m)) : ℝ :=
  ∫ v, a.elim 0 (fun i ↦ (v i : ℝ) - (P.price i : ℝ)) ∂P.recommendation s

/-- The recommendation measures sum to the prior. Following a recommendation maximizes
posterior expected utility among all products and the option of buying nothing. -/
def PricingPolicy.IsFeasibleFor {m : ℕ} (P : PricingPolicy m)
    (F : ProbabilityMeasure (Valuation m)) : Prop :=
  Measure.sum P.recommendation = (F : Measure (Valuation m)) ∧
    ∀ s a, P.weightedUtility s a ≤ P.weightedUtility s s

/-- The seller's expected revenue when the buyer follows the recommendations. -/
noncomputable def PricingPolicy.revenue {m : ℕ} (P : PricingPolicy m) : ℝ :=
  ∑ i, (P.price i : ℝ) * (P.recommendation (some i)).real univ

/-- The supremum of expected revenues over feasible posted prices and disclosure policies. -/
noncomputable def optimalPricingRevenue {m : ℕ} (F : ProbabilityMeasure (Valuation m)) : ℝ :=
  sSup {r : ℝ | ∃ P : PricingPolicy m, P.IsFeasibleFor F ∧ P.revenue = r}

/-- With endogenous information disclosure, posted pricing guarantees at least $2/3$ of
first-best welfare for every joint distribution of values with finite first-best welfare.
The two-product example in Appendix A.6 shows that no larger universal guarantee is possible. -/
@[category research open, AMS 91]
theorem two_thirds_pricing_guarantee {m : ℕ} (hm : 0 < m)
    (F : ProbabilityMeasure (Valuation m))
    (hF : Integrable bestProductValue (F : Measure (Valuation m))) :
    (2 / 3) * firstBestWelfare F ≤ optimalPricingRevenue F := by
  sorry

end Arxiv.«2502.17809»
