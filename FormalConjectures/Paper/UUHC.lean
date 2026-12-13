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
# The Unlimiting Unleashing Hypothesis Conjecture (UUHC)

*Reference:* [UUHC, issue #10483](https://github.com/google-deepmind/formal-conjectures/issues/10483),
[manuscript](https://github.com/user-attachments/files/36297040/HC_iterated.pdf), 14 December 2026.

This strengthens HC (issue #10412) by allowing arbitrary finite nonempty
chains of powers and integer-height tetration at each node.

For the analytic tetration background, see W. Paulsen,
[Tetration for complex bases](https://doi.org/10.1007/s10444-018-9615-7),
*Advances in Computational Mathematics* 45 (2019), 243–267.
-/

@[expose] public section

open scoped BigOperators Topology
open Filter

noncomputable section

namespace UnlimitingUnleashingHypothesisConjecture

/-! ## 1. Cyclotomic paths -/

/-- Degree of the power basis of ℤ[ζₙ], for n ≥ 1. -/
def degree (n : ℕ) : ℕ := 2 ^ (n - 1)

def zeta (n : ℕ) : ℂ :=
  Complex.exp (2 * (Real.pi : ℂ) * Complex.I / ((2 : ℂ) ^ n))

def ofCoords (n : ℕ) (a : Fin (degree n) → ℤ) : ℂ :=
  ∑ h : Fin (degree n), (a h : ℂ) * zeta n ^ h.val

def InR (n : ℕ) (z : ℂ) : Prop :=
  ∃ a : Fin (degree n) → ℤ, ofCoords n a = z

def InRAll (z : ℂ) : Prop :=
  ∃ n : ℕ, 1 ≤ n ∧ InR n z

def normalize (z : ℂ) : ℂ := by
  classical
  exact if InRAll z then z else z⁻¹

structure Params where
  n : ℕ
  m : ℤ
  t : ℂ
  W : ℂ

def Params.Valid (P : Params) : Prop :=
  1 ≤ P.n ∧ P.m ≠ 0 ∧
  InR P.n P.t ∧ InR P.n P.W ∧ P.W ≠ 0

/-- The affine sample t + jW. -/
def sample (P : Params) (j : ℤ) : ℂ :=
  P.t + (j : ℂ) * P.W

def visit (P : Params) (j : ℤ) : ℂ :=
  (sample P j) ^ P.m

/-- Exclude undefined negative integer powers at zero. -/
def VisitDefined (P : Params) (j : ℤ) : Prop :=
  P.m ≥ 0 ∨ sample P j ≠ 0

/-- The inclusive integer interval from 0 to s. -/
def path (s : ℤ) : Finset ℤ :=
  Finset.Icc (min 0 s) (max 0 s)

/-- Shared visits are counted once. -/
def visited (K : Finset ℤ) : Finset ℤ :=
  K.biUnion path

def pathProduct (P : Params) (s : ℤ) : ℂ :=
  ∏ j ∈ path s, visit P j

/-! ## 2. Admissibility -/

/-- Distinct nonzero coordinate occurrences, even within a single visit,
    must have coprime magnitudes with neither dividing the other. -/
def CoordCondition (q : ℕ) (J : Finset ℤ)
    (c : ℤ → Fin (degree q) → ℤ) : Prop :=
  ∀ (j l : ℤ) (h b : Fin (degree q)),
    j ∈ J → l ∈ J → (j ≠ l ∨ h ≠ b) →
    c j h ≠ 0 → c l b ≠ 0 →
    Nat.Coprime (c j h).natAbs (c l b).natAbs ∧
    ¬ ((c j h).natAbs ∣ (c l b).natAbs) ∧
    ¬ ((c l b).natAbs ∣ (c j h).natAbs)

def Admissible (P : Params) (K : Finset ℤ) : Prop :=
  P.Valid ∧ K.Nonempty ∧ 0 ∉ K ∧
  (∀ j ∈ visited K, VisitDefined P j ∧ visit P j ≠ 0) ∧
  (∀ j ∈ visited K, ∀ l ∈ visited K,
    j ≠ l → visit P j ≠ visit P l) ∧
  ∃ q : ℕ, 1 ≤ q ∧
    ∃ c : ℤ → Fin (degree q) → ℤ,
      (∀ j ∈ visited K, ofCoords q (c j) = normalize (visit P j)) ∧
      CoordCondition q (visited K) c

/-! ## 3. Powers and tetration -/

/-- One binary operation is fixed throughout the comparison. -/
inductive Operation where
  | add
  | mul
  deriving DecidableEq

def Operation.combine (op : Operation) (a b : ℂ) : ℂ :=
  match op with
  | .add => a + b
  | .mul => a * b

/-- Each step of a local transformation chain selects one transform. -/
inductive Transform where
  | power
  | tetration
  deriving DecidableEq

/-! ### Analytic branch of Kneser–Paulsen tetration

The specification uses a total Lean function only as a representation;
its values outside the declared domain are never used. On real bases
above the critical base the two principal fixed points are characterized
by the principal logarithm equation and opposite imaginary signs.
The vertical limits select Kneser's solution. Holomorphy in the base
then selects the continuation, rather than an arbitrary periodic solution.
-/

def criticalBase : ℝ := Real.exp (1 / Real.exp 1)

def heightDomain : Set ℂ := {z | -2 < z.re}

/-- The slit right half-plane. The real cut is excluded, not assigned
    either boundary value or an unrelated real tetration. -/
def paulsenBaseDomain : Set ℂ :=
  {b | 0 < b.re ∧ (b.im ≠ 0 ∨ criticalBase < b.re)}

abbrev AnalyticFamily := ℂ → ℂ → ℂ

/-- Principal fixed point, on a positive real base above the critical base. -/
def PrincipalFixedPoint (b L : ℂ) : Prop :=
  L ≠ 0 ∧ Complex.log L = Complex.log b * L

/-- Real-base Kneser normalization and both vertical limits. -/
def KneserAt (b : ℂ) (f : ℂ → ℂ) : Prop :=
  DifferentiableOn ℂ f heightDomain ∧
  f 0 = 1 ∧
  (∀ z ∈ heightDomain, f (z + 1) = Complex.exp (Complex.log b * f z)) ∧
  ∃ Lplus Lminus : ℂ,
    PrincipalFixedPoint b Lplus ∧ 0 < Lplus.im ∧
    PrincipalFixedPoint b Lminus ∧ Lminus.im < 0 ∧
    ∀ x : ℝ, -2 < x →
      Tendsto (fun y : ℝ => f ((x : ℂ) + (y : ℂ) * Complex.I)) atTop (𝓝 Lplus) ∧
      Tendsto (fun y : ℝ => f ((x : ℂ) + (y : ℂ) * Complex.I)) atBot (𝓝 Lminus)

/-- Holomorphic continuation of the normalized real-base solution.
    The identity theorem fixes the branch on a connected domain;
    no proof of the analytic existence/uniqueness theorem is included. -/
def IsPaulsenOn (D : Set ℂ) (κ : AnalyticFamily) : Prop :=
  IsOpen D ∧ IsConnected D ∧
  (∀ b : ℝ, criticalBase < b → (b : ℂ) ∈ D) ∧
  (∀ b ∈ D, b ≠ 0 ∧ b ≠ 1 ∧
    DifferentiableOn ℂ (κ b) heightDomain ∧
    κ b 0 = 1 ∧
    ∀ z ∈ heightDomain, κ b (z + 1) = Complex.exp (Complex.log b * κ b z)) ∧
  (∀ z ∈ heightDomain, DifferentiableOn ℂ (fun b => κ b z) D) ∧
  (∀ b : ℝ, criticalBase < b → KneserAt (b : ℂ) (κ (b : ℂ)))

/-- Restriction to the explicitly chosen analytic domain. -/
def IsPaulsen (κ : AnalyticFamily) : Prop := IsPaulsenOn paulsenBaseDomain κ

/-- Partial function supplied to the expression grammar. -/
abbrev Tetration := ℂ → ℂ → Option ℂ

/-- The total representation is never evaluated outside its analytic domain. -/
def restrictTetration (D : Set ℂ) (κ : AnalyticFamily) : Tetration := by
  classical
  exact fun b z => if b ∈ D ∧ z ∈ heightDomain then some (κ b z) else none

/-- Both parameters are nonzero integers. The power at zero is allowed
    for positive exponents only. Tetration is restricted to defined heights. -/
def Applies (κ : Tetration) (r : Transform) (k : ℤ) (a b : ℂ) : Prop :=
  k ≠ 0 ∧
    (match r with
     | .power => (0 < k ∨ a ≠ 0) ∧ b = a ^ k
     | .tetration => κ a (k : ℂ) = some b)

/-! ## 4. Finite transformation chains and recursive grammar -/

/-- A finite, nonempty sequence of defined transformations. Each step
    selects its own transform and nonzero integer parameter. A chain may
    switch between power and tetration or repeat either one. -/
inductive Chain (κ : Tetration) : ℂ → ℂ → Prop where
  | single (r : Transform) (k : ℤ) {a b : ℂ} :
      Applies κ r k a b → Chain κ a b
  | append (r : Transform) (k : ℤ) {a b c : ℂ} :
      Chain κ a b → Applies κ r k b c → Chain κ a c

/-- A completed chain is sealed into its leaf or binary node. There is
    no constructor that applies another transform to an already completed
    Value with unchanged support. A completed value can only be used as
    a child of a new binary node with disjoint, nonempty support. Both
    children are nonempty by construction. -/
inductive Value (κ : Tetration) (op : Operation) (X : ℤ → ℂ) :
    Finset ℤ → ℂ → Prop where
  | leaf (s : ℤ) {z : ℂ} :
      Chain κ (X s) z →
      Value κ op X {s} z
  | node {S T : Finset ℤ} {a b z : ℂ} :
      Value κ op X S a → Value κ op X T b → Disjoint S T →
      Chain κ (op.combine a b) z →
      Value κ op X (S ∪ T) z

def V (κ : Tetration) (P : Params) (op : Operation)
    (S : Finset ℤ) : Set ℂ :=
  {z | Value κ op (pathProduct P) S z}

/-! ## UUHC -/

/-- Complementary nonempty supports have no common nonzero value. -/
def Separation (κ : Tetration) : Prop :=
  ∀ (P : Params) (K : Finset ℤ), Admissible P K →
    ∀ (op : Operation) (S : Finset ℤ), S ⊆ K →
      S.Nonempty → (K \ S).Nonempty →
      ∀ z : ℂ, z ≠ 0 → z ∈ V κ P op S → z ∉ V κ P op (K \ S)

/-- Analytic existence is recorded explicitly, so failure to construct a
    family cannot make the conjecture vacuously true. This component is
    separate from the proposed arithmetic separation. -/
def PaulsenExists : Prop := ∃ κ : AnalyticFamily, IsPaulsen κ

/-- UUHC on the chosen slit right half-plane. All families satisfying
    the branch specification give the same intended values on the domain
    by analytic uniqueness. That uniqueness has not been verified in Lean. -/
def Hypothesis : Prop :=
  PaulsenExists ∧
  ∀ κ : AnalyticFamily, IsPaulsen κ →
    Separation (restrictTetration paulsenBaseDomain κ)

/-- Analytic-family existence and separation for finite transformation chains. -/
@[category research open, AMS 11 30]
theorem unlimiting_unleashing_hypothesis_conjecture : Hypothesis := by
  sorry

end UnlimitingUnleashingHypothesisConjecture
