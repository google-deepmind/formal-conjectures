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

public import Mathlib.MeasureTheory.Integral.Bochner.Set
public import Mathlib.MeasureTheory.Measure.Lebesgue.Basic

/-!
# Direct mechanisms for additive bidders

An additive buyer's expected value depends only on each item's allocation
probability. This file defines single-buyer direct mechanisms and their incentive,
participation, and revenue conditions.
-/

@[expose] public section

open MeasureTheory Set
open scoped BigOperators

namespace Economics.AdditiveAuction

/-- An additive bidder's expected utility from marginal allocation probabilities and a payment. -/
def additiveUtility {ι : Type*} [Fintype ι] (v q : ι → ℝ) (p : ℝ) : ℝ :=
  (∑ i, v i * q i) - p

/-- Receiving no items and paying nothing gives zero utility. -/
@[simp] theorem additiveUtility_zero {ι : Type*} [Fintype ι] (v : ι → ℝ) :
    additiveUtility v 0 0 = 0 := by
  simp [additiveUtility]

/-- The report space $[0,1]^m$, which has product Lebesgue measure one. -/
def unitCube (m : ℕ) : Set (Fin m → ℝ) :=
  Icc 0 1

/-- A direct mechanism specifies marginal allocation probabilities and an expected payment
for each report. -/
structure Mechanism (m : ℕ) where
  /-- The probability of receiving each item. -/
  allocation : (Fin m → ℝ) → Fin m → ℝ
  /-- The expected payment to the seller. -/
  payment : (Fin m → ℝ) → ℝ

/-- The expected utility of a buyer with values $x$ who reports $z$. -/
def Mechanism.utility {m : ℕ} (M : Mechanism m) (x z : Fin m → ℝ) : ℝ :=
  additiveUtility x (M.allocation z) (M.payment z)

/-- On the given report space, allocations are valid probabilities, truthful participation
gives nonnegative utility, and truthful reporting maximizes utility. -/
def Mechanism.IsFeasibleOn {m : ℕ} (M : Mechanism m) (reports : Set (Fin m → ℝ)) : Prop :=
  (∀ x ∈ reports, M.allocation x ∈ unitCube m ∧ 0 ≤ M.utility x x) ∧
    ∀ x ∈ reports, ∀ z ∈ reports, M.utility x z ≤ M.utility x x

/-- Under the valuation law $\mu$, a feasible mechanism has measurable allocations in the unit
cube and integrable payment. Truthful reporting is individually rational and maximizes utility
over all reports. -/
def Mechanism.IsFeasibleFor {m : ℕ} (M : Mechanism m) (μ : Measure (Fin m → ℝ)) : Prop :=
  Measurable (fun x : unitCube m ↦ M.allocation x) ∧ IntegrableOn M.payment (unitCube m) μ ∧
    M.IsFeasibleOn (unitCube m)

/-- The expected payment under the valuation law $\mu$ and truthful reporting. -/
noncomputable def Mechanism.revenueFor {m : ℕ} (M : Mechanism m) (μ : Measure (Fin m → ℝ)) : ℝ :=
  ∫ x in unitCube m, M.payment x ∂μ

end Economics.AdditiveAuction
