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

*Statement:* [Revised HC manuscript](https://github.com/user-attachments/files/36314030/HC_revised.1.pdf).

For the integer-height recurrence, see W. Paulsen, [Tetration for complex bases](https://doi.org/10.1007/s10444-018-9615-7), *Advances in Computational Mathematics* 45 (2019), 243–267.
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

/-- Exactly one transform is selected at each leaf or binary node. -/
inductive Transform where
  | power
  | tetration
  deriving DecidableEq

/-! ### Integer-height tetration

The principal-logarithm recurrence defines the integer values directly.
Both HC and UUHC use the same nonzero complex base domain. This includes
base I and extends the previous slit-right-half-plane restriction.
Height zero is an auxiliary initial value, not an allowed transformation.
-/

def tetrationNat (a : ℂ) : ℕ → ℂ
  | 0 => 1
  | n + 1 => Complex.exp (Complex.log a * tetrationNat a n)

abbrev Tetration := ℂ → ℤ → Option ℂ

def integerTetration : Tetration := by
  classical
  exact fun a k =>
    if a = 0 then none
    else if k = -1 then some 0
    else if 0 < k then some (tetrationNat a k.toNat)
    else none

/-- Both parameters are nonzero integers. The power at zero is allowed
    for positive exponents only. Tetration is restricted to defined heights. -/
def Applies (κ : Tetration) (r : Transform) (k : ℤ) (a b : ℂ) : Prop :=
  k ≠ 0 ∧
    (match r with
     | .power => (0 < k ∨ a ≠ 0) ∧ b = a ^ k
     | .tetration => κ a k = some b)

/-! ## 4. Recursive grammar -/

/-- Exact syntactic support. There is no unary constructor and no
    repeated transformation at a node. Both children of a binary node
    arise from nonempty supports by construction. -/
inductive Value (κ : Tetration) (op : Operation) (X : ℤ → ℂ) :
    Finset ℤ → ℂ → Prop where
  | leaf (s : ℤ) (r : Transform) (k : ℤ) {z : ℂ} :
      Applies κ r k (X s) z →
      Value κ op X {s} z
  | node {S T : Finset ℤ} {a b z : ℂ}
      (r : Transform) (k : ℤ) :
      Value κ op X S a → Value κ op X T b → Disjoint S T →
      Applies κ r k (op.combine a b) z →
      Value κ op X (S ∪ T) z

def V (κ : Tetration) (P : Params) (op : Operation)
    (S : Finset ℤ) : Set ℂ :=
  {z | Value κ op (pathProduct P) S z}

/-! ## HC 001 -/

/-- Complementary nonempty supports have no common nonzero value. -/
def Separation (κ : Tetration) : Prop :=
  ∀ (P : Params) (K : Finset ℤ), Admissible P K →
    ∀ (op : Operation) (S : Finset ℤ), S ⊆ K →
      S.Nonempty → (K \ S).Nonempty →
      ∀ z : ℂ, z ≠ 0 → z ∈ V κ P op S → z ∉ V κ P op (K \ S)

/-- Separation for the direct integer-height evaluator. -/
@[category research open, AMS 11 30]
theorem hypothesis_conjecture : Separation integerTetration := by
  sorry

end HypothesisConjecture
