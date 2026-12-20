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
public import FormalConjecturesFrontier.ForTauCeti.AlgebraicGeometry.Curve

/-!
# Algorithmic Mordell

*Reference:* Javanpeykar, *Effectively computing integral points on the moduli of
smooth quartic curves*, Conjecture 6.1.
[arXiv:1604.05043](https://arxiv.org/pdf/1604.05043).

A number field is presented by a monic irreducible polynomial over $\mathbb Q$.
Finite lists encode affine equations and coordinates. A computable bound on solution
codes gives a finite exhaustive search for rational points.
-/

@[expose] public noncomputable section

open AlgebraicGeometry CategoryTheory TauCeti.AlgebraicGeometry

namespace EffectiveMordell

universe u

variable (K : Type u) [Field K]

/-- A polynomial is encoded by its coefficients and finite lists of exponents. -/
abbrev PolynomialCode := List (K × List ℕ)

/-- An affine presentation consists of a number of variables and finitely many equations. -/
abbrev Presentation := ℕ × List (PolynomialCode K)

/-- Interpret a sparse polynomial code in $n$ variables; missing exponents are zero. -/
def polynomial (n : ℕ) (P : PolynomialCode K) : MvPolynomial (Fin n) K :=
  (P.map fun t ↦ MvPolynomial.monomial
    (Finsupp.equivFunOnFinite.symm (fun i : Fin n ↦ t.2.getD i.val 0)) t.1).sum

/-- The coordinate ring defined by the encoded equations. -/
abbrev CoordinateRing (E : Presentation K) :=
  MvPolynomial (Fin E.1) K ⧸ Ideal.span {p | p ∈ E.2.map (polynomial K E.1)}

/-- The equations define an affine open of a smooth proper curve of genus at least two. -/
def HasHyperbolicCompletion (E : Presentation K) : Prop :=
  ∃ C : SmoothProperCurve K, 2 ≤ C.genus ∧
    ∃ j : Spec (.of (CoordinateRing K E)) ⟶ C.toScheme,
      IsOpenImmersion j ∧ (j ≫ C.toOver.hom) =
        Spec.map (CommRingCat.ofHom (algebraMap K (CoordinateRing K E)))

/-- A tuple is a solution when every encoded polynomial vanishes on it. -/
def IsSolution (E : Presentation K) (x : Fin E.1 → K) : Prop :=
  ∀ P ∈ E.2, MvPolynomial.eval x (polynomial K E.1 P) = 0

/-- A rational coefficient is encoded as $(a,d)$, meaning $a/(d+1)$. -/
abbrev RationalCode := ℤ × ℕ

/-- Interpret the numerator and positive denominator of a rational coefficient. -/
def rational (c : RationalCode) : ℚ := (c.1 : ℚ) / ((c.2 : ℚ) + 1)

/-- A finite list of rational coefficients, in ascending degree order. -/
def rationalPolynomial (c : List RationalCode) : Polynomial ℚ :=
  ∑ i ∈ Finset.range c.length, Polynomial.C (rational (c.getD i (0, 0))) * Polynomial.X ^ i

/-- Finite input data for a number field and an affine system of equations. -/
structure Input where
  /-- Coefficients of the polynomial presenting the number field. -/
  fieldCoefficients : List RationalCode
  /-- The number of affine variables. -/
  numVars : ℕ
  /-- Sparse equations, with polynomial representatives for coefficients in the number field. -/
  equations : List (List (List RationalCode × List ℕ))

/-- Encode the input by the standard primitive-recursive encodings of tuples and lists. -/
def inputEquiv : Input ≃ List RationalCode × (ℕ × List (List (List RationalCode × List ℕ))) where
  toFun E := (E.fieldCoefficients, E.numVars, E.equations)
  invFun E := ⟨E.1, E.2.1, E.2.2⟩
  left_inv _ := rfl
  right_inv _ := rfl

instance : Primcodable Input := Primcodable.ofEquiv _ inputEquiv

namespace Input

/-- The defining polynomial of the number field. -/
def modulus (E : Input) := rationalPolynomial E.fieldCoefficients

/-- The number field obtained by adjoining a root of the defining polynomial.
The field instance requires irreducibility of `modulus`. -/
abbrev CoefficientField (E : Input) := AdjoinRoot E.modulus

/-- Interpret polynomial coefficient representatives in the presented number field. -/
def presentation (E : Input) : Presentation E.CoefficientField :=
  (E.numVars, E.equations.map (List.map fun t ↦
    (AdjoinRoot.mk E.modulus (rationalPolynomial t.1), t.2)))

end Input

/-- One computable bound on coordinate codes works for all presented number fields
and affine curves whose smooth proper completion has genus at least two. -/
@[category research open, AMS 3 11 14]
theorem effective_mordell :
    ∃ B : Input → ℕ, Computable B ∧
      ∀ (E : Input) (hmonic : E.modulus.Monic) (hirr : Irreducible E.modulus),
        letI : Fact (Irreducible E.modulus) := ⟨hirr⟩
        HasHyperbolicCompletion E.CoefficientField E.presentation →
          ∀ x : Fin E.numVars → E.CoefficientField, IsSolution E.CoefficientField E.presentation x →
            ∃ c : List (List RationalCode), c.length = E.numVars ∧
              (∀ i : Fin E.numVars,
                AdjoinRoot.mk E.modulus (rationalPolynomial (c.getD i.val [])) = x i) ∧
              Encodable.encode c ≤ B E := by
  sorry

end EffectiveMordell
