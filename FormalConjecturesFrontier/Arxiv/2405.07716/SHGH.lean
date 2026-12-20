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
public import TauCeti.AlgebraicGeometry.Blowup.IdealSheaf
public import TauCeti.AlgebraicGeometry.IntersectionNumber.Nef.Basic
public import TauCeti.AlgebraicGeometry.ProjectiveSpectrum.Polynomial.Basic

/-!
# The Segre–Harbourne–Gimigliano–Hirschowitz conjecture

*Reference:* Laface, Ugaglia and Vilches, *Equivalent conjectures on blowing-ups of
$\mathbb P^2$*, Theorem 2. [arXiv:2405.07716](https://arxiv.org/pdf/2405.07716).

We use the equivalent formulation that every nef line bundle on a blowup at very general
points is non-special: its zeroth or first cohomology vanishes. The exceptional sets live
in the scheme product $(\mathbb P^2)^r$, with its Zariski topology.
-/

@[expose] public noncomputable section

open AlgebraicGeometry CategoryTheory Limits TauCeti.AlgebraicGeometry
open Scheme.IdealSheafData

namespace SHGH

attribute [local instance] MvPolynomial.gradedAlgebra

/-- The complex projective plane over its ground field. -/
abbrev plane : Over (Spec (.of ℂ)) :=
  Over.mk (Proj.toSpecCoeff (MvPolynomial.homogeneousSubmodule (Fin 3) ℂ))

/-- Ordered configurations in the scheme product of $r$ projective planes. -/
abbrev configuration (r : ℕ) : Over (Spec (.of ℂ)) :=
  ∏ᶜ fun _ : Fin r => plane

/-- A complex point of an ordered configuration space. -/
abbrev ConfigurationPoint (r : ℕ) := Over.mk (𝟙 (Spec (.of ℂ))) ⟶ configuration r

/-- The positions of the points in a configuration. -/
def positions {r : ℕ} (p : ConfigurationPoint r) (i : Fin r) : plane.left :=
  (p ≫ Pi.π (fun _ : Fin r => plane) i).left (IsLocalRing.closedPoint ℂ)

/-- The reduced center consisting of the configured points. -/
def center {r : ℕ} (p : ConfigurationPoint r) : plane.left.IdealSheafData :=
  vanishingIdeal ⟨closure (Set.range (positions p)), isClosed_closure⟩

/-- Outside a countable union of proper closed exceptional sets, every nef line bundle
on the blowup of $\mathbb P^2$ at $r \ge 10$ distinct points is non-special. -/
@[category research open, AMS 14]
theorem shgh (r : ℕ) (hr : 10 ≤ r) :
    ∃ bad : ℕ → Set (configuration r).left,
      (∀ i, IsClosed (bad i) ∧ bad i ≠ Set.univ) ∧
      (∃ p : ConfigurationPoint r, Function.Injective (positions p) ∧
        ∀ i, p.left (IsLocalRing.closedPoint ℂ) ∉ bad i) ∧
      ∀ p : ConfigurationPoint r, Function.Injective (positions p) →
        (∀ i, p.left (IsLocalRing.closedPoint ℂ) ∉ bad i) →
        ∀ L : InvertibleSheaf (center p).blowup,
          LineBundleClass.IsNef ℂ ((center p).blowupToBase ≫ plane.hom)
            (LineBundleClass.mk L) →
          Subsingleton (Scheme.Modules.Cohomology L.obj 0) ∨
            Subsingleton (Scheme.Modules.Cohomology L.obj 1) := by
  sorry

end SHGH
