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
# The straight-jacket auction conjecture

A seller offers $m$ items to a single additive, risk-neutral buyer. The buyer's item values
are independent and uniform on $[0,1]$. With one buyer and additive utility, lotteries over
bundles can be represented by their marginal allocation probabilities and expected payments.

## References

* Y. Giannakopoulos and E. Koutsoupias,
  [Duality and optimality of auctions for uniform distributions](https://arxiv.org/abs/1404.2329),
  Definition 4.1, equation (10), and Conjecture 4.3 in the
  [journal version](https://doi.org/10.1137/16M1072218).
-/

@[expose] public section

open MeasureTheory Set Economics.AdditiveAuction
open scoped BigOperators ENNReal

namespace Arxiv.«1404.2329»

/-- Feasibility for independent uniform valuations on the unit cube. -/
def IsUniformFeasible {m : ℕ} (M : Mechanism m) : Prop :=
  M.IsFeasibleFor volume

/-- The expected payment under independent uniform valuations and truthful reporting. -/
noncomputable def uniformRevenue {m : ℕ} (M : Mechanism m) : ℝ :=
  M.revenueFor volume

/-- The utility of buying bundle $S$ when a bundle of size $r$ costs $p_r$. -/
def bundleUtility {m : ℕ} (p : ℕ → ℝ) (x : Fin m → ℝ) (S : Finset (Fin m)) : ℝ :=
  (∑ i ∈ S, x i) - p S.card

/-- The region in the $r$-dimensional slice where every nonempty bundle of its $r$ items
gives strictly negative utility. -/
def noSaleRegion (r : ℕ) (p : ℕ → ℝ) : Set (Fin r → ℝ) :=
  {x ∈ unitCube r | ∀ S : Finset (Fin r), S.Nonempty → bundleUtility p x S < 0}

/-- The price of the empty bundle is zero. For $1 \le r \le m$, the no-sale region in
the $r$-dimensional slice has volume $1-r/(m+1)$, as in equation (10). -/
def HasSlicePrices (m : ℕ) (p : ℕ → ℝ) : Prop :=
  p 0 = 0 ∧ ∀ r, 0 < r → r ≤ m →
    volume (noSaleRegion r p) = ENNReal.ofReal (1 - (r : ℝ) / ((m : ℝ) + 1))

/-- At each report, the mechanism delivers a utility-maximizing bundle at its listed price.
Any maximizing bundle can be chosen in the event of a tie. -/
def PostsBundlePrices {m : ℕ} (M : Mechanism m) (p : ℕ → ℝ) : Prop :=
  ∀ x ∈ unitCube m, ∃ S : Finset (Fin m),
    (∀ i, M.allocation x i = if i ∈ S then 1 else 0) ∧
      M.payment x = p S.card ∧
      ∀ T : Finset (Fin m), bundleUtility p x T ≤ bundleUtility p x S

/-- For every positive number of items, there exist straight-jacket prices and a mechanism
implementing them that maximizes expected revenue among all feasible mechanisms, including
randomized mechanisms. -/
@[category research open, AMS 68 91]
theorem straight_jacket_auction_optimal (m : ℕ) (hm : 0 < m) :
    ∃ p : ℕ → ℝ, HasSlicePrices m p ∧ ∃ M : Mechanism m,
      IsUniformFeasible M ∧ PostsBundlePrices M p ∧
        ∀ N : Mechanism m, IsUniformFeasible N → uniformRevenue N ≤ uniformRevenue M := by
  sorry

end Arxiv.«1404.2329»
