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
# Dominant-strategy versus Bayesian revenue for subadditive bidders

Each bidder draws a finite vector of private signals, independently across bidders and items.
The value of a bundle is monotone and subadditive and depends only on its items' signals.

## References

* Y. Cai and M. Zhao, *Simple Mechanisms for Subadditive Buyers via Duality*,
  [§1 and Informal Theorem 1](https://arxiv.org/abs/1611.06910), pose the simple-mechanism
  problem and give a logarithmic approximation for general subadditive values over
  independent items.
* P. Dütting, T. Kesselheim, and B. Lucier,
  [An $O(\log\log m)$ Prophet Inequality for Subadditive Combinatorial Auctions](https://arxiv.org/abs/2004.09784),
  Theorem I.3, improve the DSIC revenue guarantee.
* Y. Cai, R. Chen, and J. Wu, *Simultaneous Auctions are Approximately Revenue-Optimal for
  Subadditive Bidders*, [§1, question (*)](https://arxiv.org/html/2310.07977#S1) and
  [Definition 2.1](https://arxiv.org/html/2310.07977#S2). Their constant-factor result uses
  Bayes–Nash equilibrium.
* Y. Cai et al., *Nearly Tight $O(\log\log\log m)$ Prophet Inequalities for Subadditive
  Combinatorial Auctions*,
  [Appendix A.2](https://github.com/google-research/google-research/blob/master/cogentic_research_papers/subadditive_prophet_inequalities/Subadditive_Prophet_Inequalities.pdf#page=27).
  Theorem A.4 gives a growing lower bound on the revenue approximation factor for two
  sequential posted-price families.

The question below weakens the simple dominant-strategy mechanism problem to the comparison
of optimal revenues over all direct randomized DSIC and BIC mechanisms. It specifies
finite-support item signals, ex-post participation for DSIC and interim participation for BIC.
-/

@[expose] public section

open Economics (lotteryUtility)
open scoped BigOperators

namespace Arxiv.«2310.07977»

/-- A finite market with $n$ bidders and $m$ items. -/
structure Market (n m : ℕ) where
  /-- The number of signals in the support of each bidder-item marginal. -/
  supportSize : Fin n → Fin m → ℕ
  /-- The marginal signal distributions. -/
  prior : (i : Fin n) → (j : Fin m) → PMF (Fin (supportSize i j))
  /-- Each signal in the report space has positive probability. -/
  prior_full_support : ∀ i j, (prior i j).support = Set.univ
  /-- The value of each bundle for each bidder and signal vector. -/
  value : (i : Fin n) → ((j : Fin m) → Fin (supportSize i j)) → Finset (Fin m) → ℝ
  /-- The empty bundle has zero value. -/
  value_empty : ∀ i t, value i t ∅ = 0
  /-- Adding items cannot decrease a bundle's value. -/
  value_mono : ∀ i t, Monotone (value i t)
  /-- The union of two bundles is worth at most the sum of their values. -/
  value_subadditive : ∀ i t S T, value i t (S ∪ T) ≤ value i t S + value i t T
  /-- A bundle's value depends only on the signals for items in that bundle. -/
  value_local : ∀ i t t' S, (∀ j ∈ S, t j = t' j) → value i t S = value i t' S

variable {n m : ℕ}

/-- The signal vector of one bidder. -/
abbrev Market.BidderType (D : Market n m) (i : Fin n) :=
  (j : Fin m) → Fin (D.supportSize i j)

/-- The signal vectors of all bidders. -/
abbrev Market.Profile (D : Market n m) := (i : Fin n) → D.BidderType i

/-- Signals are drawn independently across both bidders and items. -/
noncomputable def Market.profileProbability (D : Market n m) (t : D.Profile) : ℝ :=
  ∏ i, ∏ j, (D.prior i j (t i j)).toReal

/-- An allocation assigns each item to at most one bidder. An item assigned `none` is withheld. -/
abbrev Allocation (n m : ℕ) := Fin m → Option (Fin n)

/-- A randomized direct mechanism assigns a lottery over feasible allocations and
an expected payment from each bidder at every report profile. -/
structure Mechanism (D : Market n m) where
  /-- The lottery over allocations. -/
  allocation : D.Profile → PMF (Allocation n m)
  /-- The expected payment to the seller, with negative values allowed. -/
  payment : D.Profile → Fin n → ℝ

variable {D : Market n m}

/-- A bidder's expected utility over the allocation lottery at a fixed report profile. -/
noncomputable def Mechanism.utility (M : Mechanism D) (i : Fin n) (x : D.BidderType i)
    (reports : D.Profile) : ℝ :=
  lotteryUtility (fun a ↦ D.value i x (Finset.univ.filter fun j ↦ a j = some i))
    (M.allocation reports) (M.payment reports i)

/-- The interim utility of reporting `r` when the bidder's true type is `x`.
Replacing the bidder's own draw by `r` averages only over rivals' reports. -/
noncomputable def Mechanism.interimUtility (M : Mechanism D) (i : Fin n)
    (x r : D.BidderType i) : ℝ :=
  ∑ t : D.Profile, D.profileProbability t * M.utility i x (Function.update t i r)

/-- At every profile of rivals' reports, truth-telling maximizes expected utility over
the mechanism's lottery and gives nonnegative expected utility. -/
def Mechanism.IsDSICAdmissible (M : Mechanism D) : Prop :=
  (∀ t i, 0 ≤ M.utility i (t i) t) ∧
    ∀ t i r, M.utility i (t i) (Function.update t i r) ≤ M.utility i (t i) t

/-- Truth-telling maximizes interim utility and gives nonnegative interim utility. -/
def Mechanism.IsBICAdmissible (M : Mechanism D) : Prop :=
  (∀ i x, 0 ≤ M.interimUtility i x x) ∧
    ∀ i x r, M.interimUtility i x r ≤ M.interimUtility i x x

/-- Expected total payments when all bidders report truthfully. -/
noncomputable def Mechanism.revenue (M : Mechanism D) : ℝ :=
  ∑ t : D.Profile, D.profileProbability t * ∑ i, M.payment t i

/-- Optimal revenue under dominant-strategy incentive compatibility and ex-post participation. -/
noncomputable def optimalDSICRevenue (D : Market n m) : ℝ :=
  sSup {r | ∃ M : Mechanism D, M.IsDSICAdmissible ∧ M.revenue = r}

/-- Optimal revenue under Bayesian incentive compatibility and interim participation. -/
noncomputable def optimalBICRevenue (D : Market n m) : ℝ :=
  sSup {r | ∃ M : Mechanism D, M.IsBICAdmissible ∧ M.revenue = r}

/-- Is there a universal $c > 0$ such that the optimal dominant-strategy revenue is at least
$c$ times the optimal Bayesian revenue for subadditive bidders over independent items with
finite-support priors? -/
@[category research open, question, AMS 91]
theorem constant_factor_dsic_revenue :
    ∃ c : ℝ, 0 < c ∧ ∀ (n m : ℕ), 0 < n → 0 < m → ∀ D : Market n m,
      c * optimalBICRevenue D ≤ optimalDSICRevenue D := by
  sorry

end Arxiv.«2310.07977»
