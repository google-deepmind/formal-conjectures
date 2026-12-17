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
# Competition complexity against the dominant-strategy optimum

Each additive bidder independently draws an item-value vector from the same product prior.
The benchmark allows lotteries. The simple auction sells each item by second price without
a reserve. Competition complexity is the least number of extra bidders that makes the simple
auction match the benchmark for every regular product prior.

## References

* M. Derakhshan, E. Ryu, S. M. Weinberg, and E. Xue,
  *Settling the competition complexity of additive buyers over independent items*,
  [Definition 2.3](https://arxiv.org/html/2403.03937v1#S2) and the
  [dominant-strategy question in §7](https://arxiv.org/html/2403.03937v1#S7).
* Y. Huang, [A Bulow–Klemperer theorem for bundling and improved approximation bounds for simple
  auctions](https://arxiv.org/html/2610.24973v2#S2), for the quantile definition of regularity.
-/

@[expose] public section

open Filter MeasureTheory Set
open Economics.AdditiveAuction (Mechanism)
open scoped BigOperators ENNReal

namespace Arxiv.«2403.03937»

/-- For $0<q<1$, the highest price whose sale probability is at least $q$. -/
noncomputable def upperTailQuantile (F : ProbabilityMeasure ℝ) (q : ℝ) : ℝ :=
  sSup {p : ℝ | 0 ≤ p ∧ ENNReal.ofReal q ≤ (F : Measure ℝ) (Ici p)}

/-- The law is supported on nonnegative values and its quantile revenue curve is concave. -/
def IsNonnegativeRegular (F : ProbabilityMeasure ℝ) : Prop :=
  (F : Measure ℝ) (Ici 0) = 1 ∧
    ConcaveOn ℝ (Ioo 0 1) (fun q ↦ q * upperTailQuantile F q)

/-- A profile of values indexed by bidder and then by item. -/
abbrev Profile (n m : ℕ) := Fin n → Fin m → ℝ

/-- The product of the marginal supports is the set of possible reports by one bidder. -/
def bidderTypes {m : ℕ} (F : Fin m → ProbabilityMeasure ℝ) : Set (Fin m → ℝ) :=
  {x | ∀ j, x j ∈ (F j : Measure ℝ).support}

/-- Report profiles in which each bidder reports a type from the same support. -/
def reportProfiles {m : ℕ} (n : ℕ) (F : Fin m → ProbabilityMeasure ℝ) : Set (Profile n m) :=
  {v | ∀ i, v i ∈ bidderTypes F}

/-- The joint law of $n$ independent draws from the same product prior. -/
noncomputable def profilePrior {m : ℕ} (n : ℕ) (F : Fin m → ProbabilityMeasure ℝ) :
    Measure (Profile n m) :=
  Measure.pi fun _ ↦ (ProbabilityMeasure.pi F : Measure (Fin m → ℝ))

/-- At each fixed profile of rival reports, an auction gives the bidder a direct mechanism. -/
abbrev Auction (n m : ℕ) :=
  (i : Fin n) → ({k : Fin n // k ≠ i} → Fin m → ℝ) → Mechanism m

/-- The direct mechanism faced by bidder $i$ when the other bidders report as in $v$. -/
def Auction.forBidder {n m : ℕ} (A : Auction n m) (v : Profile n m) (i : Fin n) : Mechanism m :=
  A i (fun k ↦ v k)

/-- The marginal allocation probabilities at the report profile. -/
def Auction.allocation {n m : ℕ} (A : Auction n m) (v : Profile n m) : Profile n m :=
  fun i ↦ (A.forBidder v i).allocation (v i)

/-- The expected payment from each bidder at the report profile. -/
def Auction.payment {n m : ℕ} (A : Auction n m) (v : Profile n m) : Fin n → ℝ :=
  fun i ↦ (A.forBidder v i).payment (v i)

/-- The mechanism is measurable and no item is assigned more than once. Against every fixed
profile of rival reports, truthful reporting maximizes utility and gives nonnegative utility.
For revenue maximization it suffices to use nonnegative payments. A payment shift depending
only on the rivals' reports can set the lowest type's utility to zero. -/
def Auction.IsAdmissible {n m : ℕ} (A : Auction n m) (F : Fin m → ProbabilityMeasure ℝ) : Prop :=
  Measurable (fun v : reportProfiles n F ↦ A.allocation v) ∧
    Measurable (fun v : reportProfiles n F ↦ A.payment v) ∧
    ∀ v ∈ reportProfiles n F,
      (∀ i, (A.forBidder v i).IsFeasibleOn (bidderTypes F)) ∧
      (∀ j, (∑ i, A.allocation v i j) ≤ 1) ∧ ∀ i, 0 ≤ A.payment v i

/-- The supremum of expected revenues over admissible auctions with $n$ bidders. -/
noncomputable def optimalDSICRevenue {m : ℕ} (n : ℕ) (F : Fin m → ProbabilityMeasure ℝ) :
    ℝ≥0∞ :=
  ⨆ A : {A : Auction n m // A.IsAdmissible F},
    ∫⁻ v in reportProfiles n F, ∑ i, ENNReal.ofReal (A.1.payment v i) ∂profilePrior n F

/-- The second-highest nonnegative bid is the largest minimum of two distinct bidders' bids.
With fewer than two bidders the payment is zero. -/
def secondHighest {n : ℕ} (bid : Fin n → ℝ) : ℝ≥0∞ :=
  Finset.univ.sup fun i ↦ (Finset.univ.erase i).sup fun k ↦ ENNReal.ofReal (min (bid i) (bid k))

/-- The expected total of the second-highest bids when each item is sold without a reserve. -/
noncomputable def separateSecondPriceRevenue {m : ℕ} (n : ℕ)
    (F : Fin m → ProbabilityMeasure ℝ) : ℝ≥0∞ :=
  ∫⁻ v, ∑ j, secondHighest (fun i ↦ v i j) ∂profilePrior n F

/-- With $c$ extra independent bidders, separate second-price auctions match the
dominant-strategy optimum for the original $n$ bidders under every regular product prior. -/
def Suffices (n m c : ℕ) : Prop :=
  ∀ F : Fin m → ProbabilityMeasure ℝ, (∀ j, IsNonnegativeRegular (F j)) →
    optimalDSICRevenue n F ≤ separateSecondPriceRevenue (n + c) F

/-- Is competition complexity against the dominant-strategy optimum $\Theta(\sqrt{nm})$,
with the same constants for all $2 \le m \le n$ as $n$ tends to infinity? -/
@[category research open, question, AMS 91]
theorem dsic_competition_complexity :
    ∃ a b : ℝ, 0 < a ∧ 0 < b ∧ ∀ᶠ n : ℕ in atTop,
      ∀ m : ℕ, 2 ≤ m → m ≤ n →
        ∃ c : ℕ, IsLeast {k | Suffices n m k} c ∧
          a * Real.sqrt ((n : ℝ) * m) ≤ c ∧ (c : ℝ) ≤ b * Real.sqrt ((n : ℝ) * m) := by
  sorry

end Arxiv.«2403.03937»
