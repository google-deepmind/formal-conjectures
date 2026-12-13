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
# The Hypothesis Conjecture (HC 001)

*Reference:* [The Hypothesis Conjecture (MathDB)](https://mathdb.com/p/c6ff3540ff68/the-four-conjectures-hereditary-heterology-homologous-and-hy), independent research manuscript, 13 December 2026.

For the analytic tetration background, see W. Paulsen, [Tetration for complex bases](https://doi.org/10.1007/s10444-018-9615-7), *Advances in Computational Mathematics* 45 (2019), 243–267.
-/

@[expose] public section

open scoped BigOperators Topology
open Filter

noncomputable section

namespace HypothesisConjecture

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

/-- An element of iℤ, stored by its integer coefficient. -/
structure ImagIndex where
  coeff : ℤ
  deriving DecidableEq

def ImagIndex.toComplex (j : ImagIndex) : ℂ :=
  (j.coeff : ℂ) * Complex.I

def ImagIndex.zero : ImagIndex := ⟨0⟩

/-- The injection ℓ ↦ iℓ, expressed using the exact index representation. -/
def ImagIndex.ofInt : ℤ ↪ ImagIndex where
  toFun k := ⟨k⟩
  inj' := by
    intro a b h
    exact congrArg ImagIndex.coeff h

structure Params where
  n : ℕ
  m : ℤ
  t : ℂ
  W : ℂ

def Params.Valid (P : Params) : Prop :=
  1 ≤ P.n ∧ P.m ≠ 0 ∧
  InR P.n P.t ∧ InR P.n P.W ∧ P.W ≠ 0

/-- For j = iℓ, t - ijW = t + ℓW. -/
def sample (P : Params) (j : ImagIndex) : ℂ :=
  P.t + (j.coeff : ℂ) * P.W

def visit (P : Params) (j : ImagIndex) : ℂ :=
  (sample P j) ^ P.m

/-- Exclude undefined negative integer powers at zero. -/
def VisitDefined (P : Params) (j : ImagIndex) : Prop :=
  P.m ≥ 0 ∨ sample P j ≠ 0

/-- The inclusive interval on iℤ from 0 to s. -/
def path (s : ImagIndex) : Finset ImagIndex :=
  (Finset.Icc (min 0 s.coeff) (max 0 s.coeff)).map ImagIndex.ofInt

/-- Shared visits are counted once. -/
def visited (K : Finset ImagIndex) : Finset ImagIndex :=
  K.biUnion path

def pathProduct (P : Params) (s : ImagIndex) : ℂ :=
  ∏ j ∈ path s, visit P j

/-! ## 2. Admissibility -/

/-- Distinct nonzero coordinate occurrences, even within a single visit,
    must have coprime magnitudes with neither dividing the other. -/
def CoordCondition (q : ℕ) (J : Finset ImagIndex)
    (c : ImagIndex → Fin (degree q) → ℤ) : Prop :=
  ∀ (j l : ImagIndex) (h b : Fin (degree q)),
    j ∈ J → l ∈ J → (j ≠ l ∨ h ≠ b) →
    c j h ≠ 0 → c l b ≠ 0 →
    Nat.Coprime (c j h).natAbs (c l b).natAbs ∧
    ¬ ((c j h).natAbs ∣ (c l b).natAbs) ∧
    ¬ ((c l b).natAbs ∣ (c j h).natAbs)

def Admissible (P : Params) (K : Finset ImagIndex) : Prop :=
  P.Valid ∧ K.Nonempty ∧ ImagIndex.zero ∉ K ∧
  (∀ j ∈ visited K, VisitDefined P j ∧ visit P j ≠ 0) ∧
  (∀ j ∈ visited K, ∀ l ∈ visited K,
    j ≠ l → visit P j ≠ visit P l) ∧
  ∃ q : ℕ, 1 ≤ q ∧
    ∃ c : ImagIndex → Fin (degree q) → ℤ,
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

def Operation.identity (op : Operation) : ℂ :=
  match op with
  | .add => 0
  | .mul => 1

/-- Exactly one transform is selected at each leaf or binary node. -/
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

def imagHeight (k : ℤ) : ℂ := (k : ℂ) * Complex.I

/-- The graph of Fᵣ,ₖ. Complex.log is the principal logarithm.
    Lean totalizes log at zero, so that input is explicitly excluded. -/
def Applies (κ : Tetration) (r : Transform) (k : ℤ) (a b : ℂ) : Prop :=
  k ≠ 0 ∧
    (match r with
     | .power => a ≠ 0 ∧ b = Complex.exp (imagHeight k * Complex.log a)
     | .tetration => κ a (imagHeight k) = some b)

/-! ## 4. Recursive grammar -/

/-- Exact syntactic support. There is no unary constructor and no
    repeated transformation at a node. Both children of a binary node
    arise from nonempty supports by construction. -/
inductive Value (κ : Tetration) (op : Operation) (X : ImagIndex → ℂ) :
    Finset ImagIndex → ℂ → Prop where
  | leaf (s : ImagIndex) (r : Transform) (k : ℤ) {z : ℂ} :
      Applies κ r k (X s) z →
      Value κ op X {s} z
  | node {S T : Finset ImagIndex} {a b z : ℂ}
      (r : Transform) (k : ℤ) :
      Value κ op X S a → Value κ op X T b → Disjoint S T →
      Applies κ r k (op.combine a b) z →
      Value κ op X (S ∪ T) z

/-- Empty supports are comparison identities only, never grammar children. -/
def V (κ : Tetration) (P : Params) (op : Operation)
    (S : Finset ImagIndex) : Set ℂ :=
  if S = ∅ then {op.identity}
  else {z | Value κ op (pathProduct P) S z}

/-! ## HC 001 -/

/-- Separation of complementary supports for the expression grammar. -/
def Separation (κ : Tetration) : Prop :=
  ∀ (P : Params) (K : Finset ImagIndex), Admissible P K →
    ∀ (op : Operation) (S : Finset ImagIndex), S ⊆ K →
      Disjoint (V κ P op S) (V κ P op (K \ S))

/-- Analytic existence is recorded explicitly, so failure to construct a
    family cannot make the conjecture vacuously true. This component is
    separate from the proposed arithmetic separation. -/
def PaulsenExists : Prop := ∃ κ : AnalyticFamily, IsPaulsen κ

/-- HC 001 on the chosen slit right half-plane. All families satisfying
    the branch specification give the same intended values on the domain
    by analytic uniqueness. That uniqueness has not been verified in Lean. -/
def Hypothesis : Prop :=
  PaulsenExists ∧
  ∀ κ : AnalyticFamily, IsPaulsen κ →
    Separation (restrictTetration paulsenBaseDomain κ)

/-- The conjecture comprises analytic-family existence and separation on complementary
supports for the specified branch. The `sorry` denotes the open research statement. -/
@[category research open, AMS 11 30]
theorem hypothesis_conjecture : Hypothesis := by
  sorry

end HypothesisConjecture
