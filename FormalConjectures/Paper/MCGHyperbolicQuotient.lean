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
# Non-elementary hyperbolic quotients of mapping class groups

Kourovka Notebook Problem 20.35 asks whether the mapping class group of every connected
orientable hyperbolic surface of finite type and complexity at least $2$ has a non-elementary
hyperbolic quotient.

A surface is a connected Hausdorff second-countable space locally homeomorphic to the plane.
It is orientable when it admits an atlas whose transition maps have winding number $1$.
It has finite type when its fundamental group is finitely generated and it has finitely many
ends. The genus is the largest number of pairwise disjoint simple closed curves whose
complement is connected. The number of punctures is the number of ends. The surface is
hyperbolic when $2g+p>2$, and its complexity is $3g+p-3$.

The mapping class group is the group of isotopy classes of orientation-preserving
homeomorphisms. A group is a non-elementary hyperbolic group when it is word-hyperbolic and
not virtually cyclic.

The December 2026 Kourovka Notebook lists Problem 20.35 with no solution comment. Behrstock,
Hagen, Martin, and Sisto proved that the mapping class group of a closed genus-$2$ surface is
fully residually non-elementary hyperbolic, and that the same conclusion holds for every
surface of complexity at least $2$ if certain hyperbolic groups are residually finite.
Mangioni and Sisto proved in 2026 that the mapping class group of a five-punctured sphere has
a non-elementary hyperbolic quotient. The question for a general surface of complexity at
least $2$ remains open.

*References:*
- [Kou26] The Kourovka Notebook, 21st edition, 2026. arXiv:1401.0300. Problem 20.35.
- [BHMS24] J. Behrstock, M. Hagen, A. Martin and A. Sisto, *A combinatorial take on
  hierarchical hyperbolicity and applications to quotients of mapping class groups*,
  J. Topol. **17** (2024), e12351. arXiv:2005.00567.
- [MS26] G. Mangioni and A. Sisto, *Cusped spaces for hierarchically hyperbolic groups, and
  applications to Dehn filling quotients*, 2026. arXiv:2602.23275.
-/

@[expose] public section

open Complex Set
open scoped Topology

namespace MCGHyperbolicQuotient

local instance : Fact (0 < 2 * Real.pi) := ⟨Real.two_pi_pos⟩

/-- The model plane of a surface chart. -/
abbrev Plane := EuclideanSpace ℝ (Fin 2)

/-- Identify the model plane with the complex numbers. -/
noncomputable def toComplex (p : Plane) : ℂ :=
  ⟨p 0, p 1⟩

/-- Identify a complex number with a point of the model plane. -/
noncomputable def ofComplex (z : ℂ) : Plane :=
  !₂[z.re, z.im]

/-- The circle of radius $r$ about $x$, parametrized by the unit interval. -/
noncomputable def planeCircle (x : Plane) (r : ℝ) (t : unitInterval) : Plane :=
  ofComplex (toComplex x + (r : ℂ) * exp (2 * Real.pi * Complex.I * (t : ℝ)))

/-- Normalize a nonzero complex number to the unit circle. -/
noncomputable def normalizeCircle (z : ℂ) (hz : z ≠ 0) : Circle where
  val := z / ‖z‖
  property := mem_sphere_zero_iff_norm.2 <| by
    rw [norm_div, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg (norm_nonneg _),
      div_self (norm_ne_zero_iff.mpr hz)]

/-- The winding number of a nowhere-zero loop in the plane. -/
noncomputable def windingNumber (γ : C(unitInterval, ℂ)) (hne : ∀ t, γ t ≠ 0)
    (hloop : γ 0 = γ 1) : ℤ :=
  let n : C(unitInterval, Circle) :=
    ⟨fun t => normalizeCircle (γ t) (hne t), by
      refine Continuous.subtype_mk ?_ _
      exact (γ.continuous.div
        (continuous_ofReal.comp (continuous_norm.comp γ.continuous)) fun t =>
          Complex.ofReal_ne_zero.mpr (norm_ne_zero_iff.mpr (hne t)))⟩
  let base : AddCircle (2 * Real.pi) := AddCircle.homeomorphCircle'.symm (n 0)
  let path : Path base base :=
    { toFun := fun t => AddCircle.homeomorphCircle'.symm (n t)
      continuous_toFun := AddCircle.homeomorphCircle'.symm.continuous.comp n.continuous
      source' := rfl
      target' := by
        have hn : n 1 = n 0 := by
          apply Subtype.ext
          change (γ 1 / ‖γ 1‖) = γ 0 / ‖γ 0‖
          simp [hloop]
        change AddCircle.homeomorphCircle'.symm (n 1) = base
        simp [base, hn] }
  AddCircle.windingNumber (FundamentalGroup.fromPath (.mk path))

/-- A map of plane domains preserves orientation at $x$ when small circles about $x$ wind once
positively about the image point. -/
def OrientationPreservingAt (φ : Plane → Plane) (U : Set Plane) (x : Plane) : Prop :=
  x ∈ U ∧ IsOpen U ∧ ContinuousOn φ U ∧
    ∃ r0 : ℝ, 0 < r0 ∧
      ∀ r : ℝ, 0 < r → r < r0 →
        (∀ t : unitInterval, planeCircle x r t ∈ U) ∧
          ∃ γ : C(unitInterval, ℂ),
            (∀ t, γ t = toComplex (φ (planeCircle x r t)) - toComplex (φ x)) ∧
              ∃ (hne : ∀ t, γ t ≠ 0) (hloop : γ 0 = γ 1),
                windingNumber γ hne hloop = 1

/-- A connected topological surface without boundary. -/
def IsTopologicalSurface (S : Type) [TopologicalSpace S] : Prop :=
  T2Space S ∧ SecondCountableTopology S ∧ ConnectedSpace S ∧
    ∀ x : S, ∃ U : Set S, IsOpen U ∧ x ∈ U ∧
      Nonempty (U ≃ₜ Metric.ball (0 : Plane) 1)

/-- Transition maps of two charts preserve orientation. -/
def TransitionPreservesOrientation {S : Type} [TopologicalSpace S]
    (e e' : OpenPartialHomeomorph S Plane) : Prop :=
  ∀ x ∈ e.target ∩ e.symm ⁻¹' e'.source,
    OrientationPreservingAt (e' ∘ e.symm) (e.target ∩ e.symm ⁻¹' e'.source) x

/-- An oriented atlas on a surface. -/
def IsOrientedAtlas {S : Type} [TopologicalSpace S]
    (charts : Set (OpenPartialHomeomorph S Plane)) : Prop :=
  (∀ x : S, ∃ e ∈ charts, x ∈ e.source) ∧
    ∀ e ∈ charts, ∀ e' ∈ charts, TransitionPreservesOrientation e e'

/-- A surface is orientable when it admits an oriented atlas. -/
def Orientable (S : Type) [TopologicalSpace S] : Prop :=
  ∃ charts : Set (OpenPartialHomeomorph S Plane), IsOrientedAtlas charts

/-- The inclusion of the complement of a larger compact set into the complement of a smaller
one. -/
def endInclusion {S : Type} [TopologicalSpace S] {K L : TopologicalSpace.Compacts S}
    (h : (K : Set S) ⊆ L) :
    {x : S // x ∉ (L : Set S)} → {x : S // x ∉ (K : Set S)} :=
  fun x => ⟨x.1, fun hx => x.2 (h hx)⟩

/-- An end of a space, recorded by a compatible choice of complementary components. -/
structure Ends (S : Type) [TopologicalSpace S] where
  /-- The complementary component selected outside each compact set. -/
  comp : ∀ K : TopologicalSpace.Compacts S,
    ConnectedComponents {x : S // x ∉ (K : Set S)}
  /-- The choices are compatible under enlargement of the compact set. -/
  compat : ∀ (K L : TopologicalSpace.Compacts S) (h : (K : Set S) ⊆ L)
      (x : {x : S // x ∉ (L : Set S)}),
    comp L = ConnectedComponents.mk x →
      comp K = ConnectedComponents.mk (endInclusion h x)

/-- A simple closed curve is a continuous injection of the circle. -/
def IsSimpleClosedCurve {S : Type} [TopologicalSpace S] (γ : C(Circle, S)) : Prop :=
  Function.Injective γ

/-- A surface realizes genus $g$ when it contains $g$ pairwise disjoint simple closed curves
with connected complement, and no larger such collection. -/
def HasGenus (S : Type) [TopologicalSpace S] (g : ℕ) : Prop :=
  (∃ γ : Fin g → C(Circle, S),
      (∀ i, IsSimpleClosedCurve (γ i)) ∧
        Pairwise (fun i j => Disjoint (range (γ i)) (range (γ j))) ∧
          ConnectedSpace {x : S // ∀ i, x ∉ range (γ i)}) ∧
    ∀ n : ℕ,
      (∃ γ : Fin n → C(Circle, S),
        (∀ i, IsSimpleClosedCurve (γ i)) ∧
          Pairwise (fun i j => Disjoint (range (γ i)) (range (γ j))) ∧
            ConnectedSpace {x : S // ∀ i, x ∉ range (γ i)}) →
        n ≤ g

/-- A finite-type orientable surface. -/
def FiniteTypeOrientableSurface (S : Type) [TopologicalSpace S] : Prop :=
  IsTopologicalSurface S ∧ Orientable S ∧ Finite (Ends S) ∧
    ∃ x : S, Group.FG (FundamentalGroup S x)

/-- A finite-type surface is hyperbolic when $2g+p>2$. -/
def HyperbolicFiniteTypeSurface (S : Type) [TopologicalSpace S] : Prop :=
  ∃ g p : ℕ, HasGenus S g ∧ Nat.card (Ends S) = p ∧ 2 < 2 * g + p

/-- The complexity $3g+p-3$ is at least $2$. -/
def ComplexityAtLeastTwo (S : Type) [TopologicalSpace S] : Prop :=
  ∃ g p : ℕ, HasGenus S g ∧ Nat.card (Ends S) = p ∧ 5 ≤ 3 * g + p

/-- A homeomorphism preserves the orientation determined by an oriented atlas. -/
def IsOrientationPreserving {S : Type} [TopologicalSpace S]
    (charts : Set (OpenPartialHomeomorph S Plane)) (f : S ≃ₜ S) : Prop :=
  ∀ e ∈ charts, ∀ x ∈ e.source,
    ∃ e' ∈ charts, f x ∈ e'.source ∧
      OrientationPreservingAt (e' ∘ f ∘ e.symm)
        (e.target ∩ e.symm ⁻¹' (f ⁻¹' e'.source)) (e x)

/-- An isotopy is a homeomorphism of the cylinder that preserves the time coordinate. -/
def Isotopic {S : Type} [TopologicalSpace S] (f g : S ≃ₜ S) : Prop :=
  ∃ H : unitInterval × S ≃ₜ unitInterval × S,
    (∀ t x, (H (t, x)).1 = t) ∧
      (∀ x, (H (0, x)).2 = f x) ∧
        (∀ x, (H (1, x)).2 = g x)

/-- The constant cylinder homeomorphism of a self-homeomorphism. -/
def cylinderOfHomeomorph {S : Type} [TopologicalSpace S] (f : S ≃ₜ S) :
    unitInterval × S ≃ₜ unitInterval × S :=
  (Homeomorph.refl unitInterval).prodCongr f

/-- The identity is isotopic to itself. -/
@[category API, AMS 20 57]
theorem isotopic_refl_raw {S : Type} [TopologicalSpace S] (f : S ≃ₜ S) : Isotopic f f := by
  refine ⟨cylinderOfHomeomorph f, ?_, ?_, ?_⟩
  · intro t x; rfl
  · intro x; rfl
  · intro x; rfl

/-- Reverse a time-preserving cylinder homeomorphism. -/
def reverseCylinder {S : Type} [TopologicalSpace S]
    (H : unitInterval × S ≃ₜ unitInterval × S) :
    unitInterval × S ≃ₜ unitInterval × S :=
  (unitInterval.symmHomeomorph.prodCongr (Homeomorph.refl S)).trans
    (H.trans (unitInterval.symmHomeomorph.prodCongr (Homeomorph.refl S)))

/-- Isotopy is symmetric. -/
@[category API, AMS 20 57]
theorem isotopic_symm_raw {S : Type} [TopologicalSpace S] {f g : S ≃ₜ S}
    (h : Isotopic f g) : Isotopic g f := by
  obtain ⟨H, htime, h0, h1⟩ := h
  refine ⟨reverseCylinder H, ?_, ?_, ?_⟩
  · intro t x
    simp [reverseCylinder, htime, unitInterval.symm_symm]
  · intro x
    simp [reverseCylinder, unitInterval.symm]
    exact h1 x
  · intro x
    simp [reverseCylinder, unitInterval.symm]
    exact h0 x

/-- The complex coordinate maps are mutually inverse. -/
@[category API, AMS 20 57]
theorem toComplex_ofComplex (z : ℂ) : toComplex (ofComplex z) = z := by
  apply Complex.ext <;> simp [toComplex, ofComplex]

/-- The plane coordinate maps are mutually inverse. -/
@[category API, AMS 20 57]
theorem ofComplex_toComplex (p : Plane) : ofComplex (toComplex p) = p := by
  ext i
  fin_cases i <;> simp [toComplex, ofComplex]

/-- A group is virtually cyclic when it has a cyclic subgroup of finite index. -/
def VirtuallyCyclic (G : Type*) [Group G] : Prop :=
  ∃ H : Subgroup G, H.FiniteIndex ∧ IsCyclic H

/-- A non-elementary hyperbolic group is word-hyperbolic and not virtually cyclic. -/
def NonElementaryHyperbolic (G : Type*) [Group G] : Prop :=
  Group.IsHyperbolic G ∧ ¬ VirtuallyCyclic G

/-- Orientation-preserving self-homeomorphisms. -/
abbrev OrientedHomeomorph (S : Type) [TopologicalSpace S]
    (charts : Set (OpenPartialHomeomorph S Plane)) :=
  {f : S ≃ₜ S // IsOrientationPreserving charts f}

/-- The identity is isotopic to itself. -/
@[category test, AMS 20 57]
theorem isotopic_refl {S : Type} [TopologicalSpace S] (f : S ≃ₜ S) : Isotopic f f :=
  isotopic_refl_raw f

/-- Isotopy is symmetric. -/
@[category test, AMS 20 57]
theorem isotopic_symm {S : Type} [TopologicalSpace S] {f g : S ≃ₜ S} (h : Isotopic f g) :
    Isotopic g f :=
  isotopic_symm_raw h

/-- Every finite group is virtually cyclic. -/
@[category test, AMS 20 57]
theorem finite_virtuallyCyclic (G : Type*) [Group G] [Finite G] : VirtuallyCyclic G := by
  refine ⟨⊥, (Subgroup.finiteIndex_bot_iff).2 inferInstance, inferInstance⟩

/-- The trivial group is hyperbolic. -/
@[category test, AMS 20 57]
theorem punit_isHyperbolic : Group.IsHyperbolic PUnit :=
  inferInstance

/-- A closed surface of genus $2$ has complexity at least $2$. -/
@[category test, AMS 20 57]
theorem closed_genus_two_complexity : 5 ≤ 3 * 2 + 0 := by
  decide

/--
Does the mapping class group of every connected orientable hyperbolic surface of finite type
and complexity at least $2$ have a non-elementary hyperbolic quotient?
-/
@[category research open, question, AMS 20 57]
theorem kourovka_20_35 :
    ∀ (S : Type) [TopologicalSpace S],
      FiniteTypeOrientableSurface S →
        HyperbolicFiniteTypeSurface S →
          ComplexityAtLeastTwo S →
            ∀ charts : Set (OpenPartialHomeomorph S Plane),
              IsOrientedAtlas charts →
                ∃ (Q : Type) (_ : Group Q)
                  (φ : OrientedHomeomorph S charts → Q),
                  NonElementaryHyperbolic Q ∧ Function.Surjective φ ∧
                    (∀ f g : OrientedHomeomorph S charts,
                      Isotopic f.1 g.1 → φ f = φ g) ∧
                      ∀ f g : OrientedHomeomorph S charts,
                        ∀ hfg : IsOrientationPreserving charts (f.1 * g.1),
                          φ ⟨f.1 * g.1, hfg⟩ = φ f * φ g := by
  sorry

end MCGHyperbolicQuotient
