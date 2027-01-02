/-
Copyright 2027 The Formal Conjectures Authors.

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

public import Mathlib.AlgebraicGeometry.EllipticCurve.Affine.Point
public import Mathlib.FieldTheory.IntermediateField.Adjoin.Basic
public import Mathlib.FieldTheory.IsAlgClosed.AlgebraicClosure
public import Mathlib.NumberTheory.NumberField.Completion.FinitePlace
public import Mathlib.NumberTheory.NumberField.Completion.InfinitePlace
public import Mathlib.RingTheory.DedekindDomain.Different
public import Mathlib.RingTheory.Ideal.Norm.AbsNorm
public import Mathlib.RingTheory.Ideal.Norm.RelNorm

import Mathlib.Tactic.Ring

/-!
# Quadratic twists of elliptic curves over number fields

The quadratic twists of an elliptic curve $E$ over a field $K$ are indexed by the square classes
$a \in K^\times / K^{\times 2}$. Over a number field we order them by the absolute norm of the
relative discriminant of $K(\sqrt a)/K$, and we describe families of twists with prescribed images
of $a$ in the square classes of completions of $K$.

## References

* [Li27] Yifeng Li. Goldfeld's conjecture over every number field: ranks of quadratic twists in
  discriminant order with prescribed local classes, Zenodo preprint (2027),
  [doi](https://doi.org/10.5281/zenodo.25857822).
-/

@[expose] public section

open NumberField IsDedekindDomain
open Module (finrank)

namespace Field

/-- The group $K^\times / K^{\times 2}$ of square classes of a field $K$. -/
abbrev SquareClass (K : Type*) [Field K] := Kˣ ⧸ (powMonoidHom 2 : Kˣ →* Kˣ).range

end Field

open Field (SquareClass)

namespace NumberField

/-- The relative discriminant $\mathfrak d_{L/K} = N_{L/K}(\mathfrak D_{L/K})$ of an extension of
number fields, the relative norm of its different ideal. -/
noncomputable def relativeDiscriminant (K L : Type*) [Field K] [NumberField K] [Field L]
    [NumberField L] [Algebra K L] : Ideal (𝓞 K) :=
  Ideal.relNorm (𝓞 K) (differentIdeal (𝓞 K) (𝓞 L))

end NumberField

namespace WeierstrassCurve

variable {K : Type*} [Field K]

/-- The quadratic twist $y^2 = x^3 + \frac{d b_2}{4} x^2 + \frac{d^2 b_4}{2} x + \frac{d^3 b_6}{4}$
of $E$ by $d$. In characteristic $0$, completing the square turns $E$ into
$y^2 = x^3 + \frac{b_2}{4} x^2 + \frac{b_4}{2} x + \frac{b_6}{4}$, and for $d \neq 0$ the curve
above is its twist by $K(\sqrt d)$. -/
def quadraticTwist (E : WeierstrassCurve K) (d : K) : WeierstrassCurve K :=
  { a₁ := 0, a₂ := d * E.b₂ / 4, a₃ := 0, a₄ := d ^ 2 * E.b₄ / 2, a₆ := d ^ 3 * E.b₆ / 4 }

/-- The discriminant of the twist of $E$ by $d$ is $d^6 \Delta(E)$. -/
theorem Δ_quadraticTwist [CharZero K] (E : WeierstrassCurve K) (d : K) :
    (quadraticTwist E d).Δ = d ^ 6 * E.Δ := by
  simp only [quadraticTwist, Δ, b₂, b₄, b₆, b₈]
  ring

/-- The twist of an elliptic curve by $d \neq 0$ is an elliptic curve. -/
theorem isElliptic_quadraticTwist [CharZero K] (E : WeierstrassCurve K) [E.IsElliptic] {d : K}
    (hd : d ≠ 0) : (quadraticTwist E d).IsElliptic where
  isUnit := by
    rw [Δ_quadraticTwist]
    exact (isUnit_iff_ne_zero.mpr (pow_ne_zero 6 hd)).mul E.isUnit_Δ

open scoped Classical in
/-- The rank of the twist $E^a$ of $E$ by a square class $a$, computed with a representative of
$a$. Twists by representatives of the same class are isomorphic, so the rank does not depend on
the choice. -/
noncomputable abbrev twistRank (E : WeierstrassCurve K) (a : SquareClass K) : ℕ :=
  finrank ℤ (quadraticTwist E (Quotient.out a).val).toAffine.Point

/-- The model $E$ has $\mathfrak p$-integral coefficients and its discriminant is a unit at
$\mathfrak p$. -/
def GoodModelAt [NumberField K] (E : WeierstrassCurve K) (p : HeightOneSpectrum (𝓞 K)) : Prop :=
  (p.valuation K E.a₁ ≤ 1 ∧ p.valuation K E.a₂ ≤ 1 ∧ p.valuation K E.a₃ ≤ 1 ∧
    p.valuation K E.a₄ ≤ 1 ∧ p.valuation K E.a₆ ≤ 1) ∧ p.valuation K E.Δ = 1

/-- The finite set $S$ of primes of $K$ contains the primes above $2$ and the primes at which the
model $E$ is not integral with unit discriminant. -/
def Covers [NumberField K] (E : WeierstrassCurve K) (S : Finset (HeightOneSpectrum (𝓞 K))) :
    Prop :=
  (∀ p : HeightOneSpectrum (𝓞 K), (2 : 𝓞 K) ∈ p.asIdeal → p ∈ S) ∧ ∀ p, p ∉ S → GoodModelAt E p

end WeierstrassCurve

namespace Field.SquareClass

variable {K : Type*} [Field K]

/-- A square root, in the algebraic closure of $K$, of a representative of the square class $a$. -/
noncomputable def squareRoot (a : SquareClass K) : AlgebraicClosure K :=
  Classical.epsilon fun t ↦ t ^ 2 = algebraMap K (AlgebraicClosure K) (Quotient.out a).val

/-- The field $K(\sqrt a)$ inside the algebraic closure of $K$. It is $K$ if $a$ is trivial and a
quadratic extension of $K$ otherwise. -/
noncomputable abbrev quadraticExtension (a : SquareClass K) :
    IntermediateField K (AlgebraicClosure K) :=
  IntermediateField.adjoin K {squareRoot a}

/-- The field $K(\sqrt a)$ is a number field. -/
instance [NumberField K] (a : SquareClass K) : NumberField (quadraticExtension a) :=
  have : FiniteDimensional K (quadraticExtension a) :=
    IntermediateField.adjoin.finiteDimensional (Algebra.IsIntegral.isIntegral _)
  NumberField.of_module_finite K _

/-- The absolute norm of the relative discriminant of $K(\sqrt a)/K$. It is $1$ if $a$ is
trivial. -/
noncomputable def relativeDiscriminantNorm [NumberField K] (a : SquareClass K) : ℕ :=
  Ideal.absNorm (relativeDiscriminant K (quadraticExtension a))

variable (K) in
/-- The square classes $a$ of $K$ with $N(\mathfrak d_{K(\sqrt a)/K}) \le X$. -/
def discriminantLE [NumberField K] (X : ℕ) : Set (SquareClass K) :=
  {a | relativeDiscriminantNorm a ≤ X}

/-- The image of a square class of $K$ in the square classes of an extension $k$ of $K$, such as a
completion of $K$. -/
noncomputable def localClass (k : Type*) [Field k] [Algebra K k] (a : SquareClass K) :
    SquareClass k :=
  QuotientGroup.mk (Units.map (algebraMap K k : K →* k) (Quotient.out a))

/-- The square classes $a$ with the same image as $a_0$ in the square classes of the completion
$K_{\mathfrak p}$ for every prime $\mathfrak p \in S$. -/
def localFamily [NumberField K] (S : Finset (HeightOneSpectrum (𝓞 K))) (a₀ : SquareClass K) :
    Set (SquareClass K) :=
  {a | ∀ p ∈ S, localClass (p.adicCompletion K) a = localClass (p.adicCompletion K) a₀}

/-- The square classes $a$ with the same image as $a_0$ in the square classes of the completion
$K_v$ for every infinite place $v$, that is, with the signs of $a_0$ at the real places. -/
def archimedeanFamily [NumberField K] (a₀ : SquareClass K) : Set (SquareClass K) :=
  {a | ∀ v : InfinitePlace K, localClass v.Completion a = localClass v.Completion a₀}

end Field.SquareClass
