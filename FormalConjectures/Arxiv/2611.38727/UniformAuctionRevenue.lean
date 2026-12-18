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
# Optimal dominant-strategy auction revenue for two uniform items

Two additive bidders compete for two items. The four values are independent and uniform
on $[0,1]$. The seller can randomize, treat the bidders asymmetrically, and withhold either item.

## References

* G. Okada and S. Mikami, *Revenue-optimal auctions for two additive bidders with two uniformly
  valued items*, [Definitions 1–2](https://arxiv.org/html/2611.38727v2#S2.SS1) and the
  [unshifted benchmark in §5](https://arxiv.org/html/2611.38727v2#S5).
-/

@[expose] public section

open MeasureTheory Set
open Economics.AdditiveAuction (additiveUtility)
open scoped BigOperators

namespace Arxiv.«2611.38727»

/-- A valuation profile indexed by bidder and then by item. -/
abbrev ValuationProfile := Fin 2 → Fin 2 → ℝ

/-- The report space $[0,1]^4$. Product Lebesgue measure restricted to this cube is the
joint law of the four independent uniform values. -/
def reportSpace : Set ValuationProfile :=
  Icc 0 1

/-- A direct mechanism gives each bidder marginal allocation probabilities for the two items
and an expected payment to the seller. -/
structure Mechanism where
  /-- The probability of allocating each item to each bidder. -/
  allocation : ValuationProfile → Fin 2 → Fin 2 → ℝ
  /-- The expected payment from each bidder. -/
  payment : ValuationProfile → Fin 2 → ℝ

/-- The utility of bidder $i$ with true values $x$ at the report profile $v$. -/
def Mechanism.utility (M : Mechanism) (i : Fin 2) (x : Fin 2 → ℝ) (v : ValuationProfile) : ℝ :=
  additiveUtility x (M.allocation v i) (M.payment v i)

/-- Allocations and payments are Borel measurable, each payment is integrable, and each item
can be assigned at most once. Truthful reporting gives nonnegative utility and maximizes utility
for each bidder at every fixed report of the other bidder. -/
def Mechanism.IsAdmissible (M : Mechanism) : Prop :=
  Measurable (fun v : reportSpace ↦ M.allocation v) ∧
    Measurable (fun v : reportSpace ↦ M.payment v) ∧
    (∀ i, IntegrableOn (fun v ↦ M.payment v i) reportSpace) ∧
    (∀ v ∈ reportSpace, ∀ i j, 0 ≤ M.allocation v i j) ∧
    (∀ v ∈ reportSpace, ∀ j, (∑ i, M.allocation v i j) ≤ 1) ∧
    (∀ v ∈ reportSpace, ∀ i, 0 ≤ M.utility i (v i) v) ∧
    ∀ v ∈ reportSpace, ∀ i, ∀ x : Icc (0 : Fin 2 → ℝ) 1,
      M.utility i (v i) (Function.update v i (x : Fin 2 → ℝ)) ≤ M.utility i (v i) v

/-- Expected total payment to the seller when both bidders report truthfully. -/
noncomputable def Mechanism.revenue (M : Mechanism) : ℝ :=
  ∫ v in reportSpace, ∑ i, M.payment v i

/-- The unknown optimal expected revenue in the unshifted uniform benchmark. -/
noncomputable def optimal_dsic_revenue.answer : ℝ := by
  sorry

/-- What is the supremum of expected revenue over dominant-strategy incentive compatible,
ex-post individually rational mechanisms for two additive bidders and two items with independent
uniform $[0,1]$ values? -/
@[category research open, question value, AMS 91]
theorem optimal_dsic_revenue :
    IsLUB {r : ℝ | ∃ M : Mechanism, M.IsAdmissible ∧ M.revenue = r}
      optimal_dsic_revenue.answer := by
  sorry

end Arxiv.«2611.38727»
