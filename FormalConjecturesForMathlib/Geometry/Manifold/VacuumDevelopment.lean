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

public import FormalConjecturesForMathlib.Geometry.Manifold.CoordinateCurvature
public import Mathlib.Algebra.Algebra.Bilinear
public import Mathlib.Analysis.Calculus.Deriv.Basic
public import Mathlib.Geometry.Manifold.LocalDiffeomorph

/-!
# Vacuum Cauchy developments of compact initial hypersurfaces

The orthogonal splitting theorem of Bernal and Sánchez represents a globally hyperbolic
spacetime with given smooth spacelike Cauchy hypersurface $\Sigma$ by a metric of the
form $-N^2 dt^2+h_t$ on $\mathbb R\times\Sigma$, with the hypersurface at $t=0$.
For compact $\Sigma$, a smooth metric of this form with positive lapse and positive
definite spatial metrics has Cauchy time slices. This allows us to model the vacuum
Cauchy problem without choosing a coordinate chart covering an entire spacetime.

* H. Ringström, [Cosmic Censorship for Gowdy Spacetimes](https://doi.org/10.12942/lrr-2010-2),
  Section 4.1, Definitions 1–3.
* A. N. Bernal and M. Sánchez, [Further results on the smoothability of Cauchy
  hypersurfaces and Cauchy time functions](https://arxiv.org/abs/gr-qc/0512095).
-/

@[expose] public section

noncomputable section

open scoped Manifold ContDiff BigOperators

namespace LorentzianGeometry

open Coordinates

universe u

/-- The coordinate model for a spatial hypersurface. -/
abbrev Space := EuclideanSpace ℝ (Fin 3)

/-- The four-dimensional coordinate model, with time as the first component. -/
abbrev Spacetime := ModelProd ℝ Space

abbrev spaceModel : ModelWithCorners ℝ Space Space := 𝓘(ℝ, Space)

abbrev spacetimeModel : ModelWithCorners ℝ (ℝ × Space) Spacetime :=
  𝓘(ℝ, ℝ).prod spaceModel

/-- The coordinate frame of the spacetime model, ordered by time then space. -/
def spacetimeFrame : Fin 4 → ℝ × Space :=
  Fin.cases (1, 0) (fun i ↦ (0, coordinateFrame 3 i))

variable {X : Type u} [TopologicalSpace X] [ChartedSpace Space X]

/-- Smooth vacuum initial data on a three-dimensional manifold, with a Riemannian
metric, a symmetric second fundamental form, and the vacuum constraints in charts. -/
structure VacuumInitialData (X : Type u) [TopologicalSpace X] [ChartedSpace Space X] where
  h : CovariantTwoTensor spaceModel X
  K : CovariantTwoTensor spaceModel X
  hSymmetric : h.IsSymmetric
  hPositive : h.IsPositiveDefinite
  KSymmetric : K.IsSymmetric
  hSmooth : h.IsRegular ∞
  KSmooth : K.IsRegular ∞
  constraints : ∀ (c : X) (z : Space), z ∈ (extChartAt spaceModel c).target →
    VacuumConstraints (coordinateFrame 3) (h.chartMatrix (coordinateFrame 3) c)
      (K.chartMatrix (coordinateFrame 3) c) z

namespace VacuumInitialData

/-- The neighborhood controlling differences of coordinate coefficients of derivative
order $m$ on a compact subset of a chart. -/
def chartNeighborhood (D : VacuumInitialData X) (c : X) (S : Set Space) (m : ℕ)
    (ε : ℝ) : Set (VacuumInitialData X) :=
  {D' | ∀ z ∈ S, ∀ i j : Fin 3,
    ‖iteratedFDeriv ℝ m (fun y ↦ D'.h.chartMatrix (coordinateFrame 3) c y i j) z -
      iteratedFDeriv ℝ m (fun y ↦ D.h.chartMatrix (coordinateFrame 3) c y i j) z‖ < ε ∧
    ‖iteratedFDeriv ℝ m (fun y ↦ D'.K.chartMatrix (coordinateFrame 3) c y i j) z -
      iteratedFDeriv ℝ m (fun y ↦ D.K.chartMatrix (coordinateFrame 3) c y i j) z‖ < ε}

theorem mem_chartNeighborhood_self (D : VacuumInitialData X) (c : X) (S : Set Space)
    (m : ℕ) {ε : ℝ} (hε : 0 < ε) : D ∈ D.chartNeighborhood c S m ε := by
  simp [chartNeighborhood, hε]

/-- The relative smooth compact-open topology of the two initial tensor fields.
The subbasic neighborhoods control derivatives on compact subsets of chart targets. -/
@[instance_reducible]
def smoothTopology (X : Type u) [TopologicalSpace X] [ChartedSpace Space X] :
    TopologicalSpace (VacuumInitialData X) :=
  TopologicalSpace.generateFrom {U | ∃ (D : VacuumInitialData X) (c : X)
    (S : Set Space) (m : ℕ) (ε : ℝ), IsCompact S ∧ S ⊆ (extChartAt spaceModel c).target ∧ 0 < ε ∧
    U = D.chartNeighborhood c S m ε}

end VacuumInitialData

/-- Orthogonal product metric $-N^2 dt^2+h_t$ on $\mathbb R\times\Sigma$. -/
def splitMetric (N : ℝ × X → ℝ) (h : ℝ → CovariantTwoTensor spaceModel X) :
    CovariantTwoTensor spacetimeModel (ℝ × X) :=
  fun p ↦
    let dt : TangentSpace spacetimeModel p →ₗ[ℝ] ℝ :=
      (mfderiv spacetimeModel 𝓘(ℝ, ℝ) Prod.fst p).toLinearMap
    let dx := (mfderiv spacetimeModel spaceModel Prod.snd p).toLinearMap
    (- (N p ^ 2)) • (LinearMap.mul ℝ ℝ).compl₁₂ dt dt +
      (h p.1 p.2).compl₁₂ dx dx

theorem splitMetric_apply (N : ℝ × X → ℝ) (h : ℝ → CovariantTwoTensor spaceModel X)
    (p : ℝ × X) (v w : ℝ × Space) :
    splitMetric N h p v w = -(N p ^ 2) * v.1 * w.1 + h p.1 p.2 v.2 w.2 := by
  simp only [splitMetric, mfderiv_fst, mfderiv_snd]
  change -(N p ^ 2) * (v.1 * w.1) + h p.1 p.2 v.2 w.2 = _
  ring

section Lorentzian

variable {M M' : Type u} [TopologicalSpace M] [TopologicalSpace M']
    [ChartedSpace Spacetime M] [ChartedSpace Spacetime M']

/-- The signature $(-,+,+,+)$ on every tangent space, expressed by a linear change of basis
to the standard Minkowski form. -/
def HasLorentzSignature (g : CovariantTwoTensor spacetimeModel M) : Prop :=
  ∀ p, ∃ e : TangentSpace spacetimeModel p ≃ₗ[ℝ] (ℝ × Space),
    ∀ v w, g p v w = -(e v).1 * (e w).1 + ∑ i : Fin 3, (e v).2 i * (e w).2 i

/-- The vacuum Einstein equations, expressed as vanishing of all coordinate Ricci
components in each chart. -/
def IsRicciFlat (g : CovariantTwoTensor spacetimeModel M) : Prop :=
  ∀ (c : M) (z : ℝ × Space), z ∈ (extChartAt spacetimeModel c).target →
    ∀ i j, ricci spacetimeFrame (g.chartMatrix spacetimeFrame c) z i j = 0

/-- A smooth isometric embedding of same-dimensional manifolds whose image is open. -/
def IsIsometricOpenEmbedding (g : CovariantTwoTensor spacetimeModel M)
    (g' : CovariantTwoTensor spacetimeModel M') (f : M → M') : Prop :=
  Function.Injective f ∧ IsLocalDiffeomorph spacetimeModel spacetimeModel ∞ f ∧
    ∀ p v w, g p v w =
      g' (f p) (mfderiv spacetimeModel spacetimeModel f p v)
        (mfderiv spacetimeModel spacetimeModel f p w)

theorem IsIsometricOpenEmbedding.isOpenEmbedding
    {g : CovariantTwoTensor spacetimeModel M} {g' : CovariantTwoTensor spacetimeModel M'}
    {f : M → M'} (hf : IsIsometricOpenEmbedding g g' f) : Topology.IsOpenEmbedding f :=
  hf.2.1.isLocalHomeomorph.isOpenEmbedding_of_injective hf.1

theorem IsIsometricOpenEmbedding.id (g : CovariantTwoTensor spacetimeModel M) :
    IsIsometricOpenEmbedding g g id := by
  refine ⟨Function.injective_id, (Diffeomorph.refl spacetimeModel M ∞).isLocalDiffeomorph, ?_⟩
  intro p v w
  simp [mfderiv_id]

end Lorentzian

/-- A vacuum development in a global orthogonal splitting with the specified initial
hypersurface at time zero. The lapse is positive and all spatial slices have positive
definite metrics. For compact $\Sigma$ the slices are Cauchy hypersurfaces. -/
structure VacuumDevelopment (D : VacuumInitialData X) where
  lapse : ℝ × X → ℝ
  spatialMetric : ℝ → CovariantTwoTensor spaceModel X
  lapsePositive : ∀ p, 0 < lapse p
  spatialSymmetric : ∀ t, (spatialMetric t).IsSymmetric
  spatialPositive : ∀ t, (spatialMetric t).IsPositiveDefinite
  smooth : (splitMetric lapse spatialMetric).IsRegular ∞
  vacuum : IsRicciFlat (splitMetric lapse spatialMetric)
  initialMetric : spatialMetric 0 = D.h
  initialSecondForm : ∀ (x : X) (u v : TangentSpace spaceModel x),
    D.K x u v = (2 * lapse (0, x))⁻¹ *
      deriv (fun t ↦ spatialMetric t x u v) 0

namespace VacuumDevelopment

variable {D : VacuumInitialData X}

/-- The metric of a vacuum development. -/
def metric (M : VacuumDevelopment D) : CovariantTwoTensor spacetimeModel (ℝ × X) :=
  splitMetric M.lapse M.spatialMetric

/-- A maximal development contains every other development of the same initial data
via a time-orientation-preserving isometric embedding fixing the initial hypersurface.
The product time is future-directed. -/
def IsMaximal (M : VacuumDevelopment D) : Prop :=
  ∀ M' : VacuumDevelopment D, ∃ f : ℝ × X → ℝ × X,
    IsIsometricOpenEmbedding M'.metric M.metric f ∧
    (∀ x : X, f (0, x) = (0, x)) ∧
    ∀ p : ℝ × X, 0 < deriv (fun t : ℝ ↦ (f (t, p.2)).1) p.1

/-- The development is $C^2$-inextendible as a Lorentzian manifold. The extension
manifold can be any connected smooth four-manifold with a $C^2$ Lorentzian metric. -/
def IsC2Inextendible (M : VacuumDevelopment D) : Prop :=
  ∀ (N : Type u) [TopologicalSpace N] [T2Space N] [SecondCountableTopology N]
    [ConnectedSpace N] [ChartedSpace Spacetime N] [IsManifold spacetimeModel ∞ N]
    (g : CovariantTwoTensor spacetimeModel N),
    HasLorentzSignature g → g.IsRegular 2 →
    ∀ f : ℝ × X → N, IsIsometricOpenEmbedding M.metric g f → Function.Surjective f

end VacuumDevelopment

end LorentzianGeometry
