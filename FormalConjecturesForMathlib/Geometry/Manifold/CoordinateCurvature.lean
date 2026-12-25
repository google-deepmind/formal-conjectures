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

public import Mathlib.Analysis.Calculus.ContDiff.Basic
public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.Geometry.Manifold.MFDeriv.SpecificFunctions
public import Mathlib.LinearAlgebra.BilinearMap
public import Mathlib.LinearAlgebra.Matrix.NonsingularInverse

/-!
# Coordinate expressions for curvature and the vacuum constraint equations

The Christoffel and Ricci expressions use derivatives along a constant coordinate frame.
They apply to nondegenerate metrics of either signature, including Riemannian and Lorentzian
metrics. A covariant two-tensor on a manifold is expressed in coordinates using the
derivative of the inverse chart.

* H. Ringström, [Cosmic Censorship for Gowdy Spacetimes](https://doi.org/10.12942/lrr-2010-2), Section 4.1.
-/

@[expose] public section

noncomputable section

open scoped Manifold ContDiff BigOperators

namespace LorentzianGeometry

/-- The standard coordinate frame on Euclidean space. -/
def coordinateFrame (n : ℕ) (i : Fin n) : EuclideanSpace ℝ (Fin n) :=
  EuclideanSpace.single i 1

namespace Coordinates

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {n : ℕ}

/-- Directional partial derivative along the `i`-th vector of a constant coordinate frame. -/
def partialDeriv (b : Fin n → E) (i : Fin n) (f : E → ℝ) (x : E) : ℝ :=
  fderiv ℝ f x (b i)

/-- Christoffel symbols of a metric in a constant coordinate basis. -/
def christoffel (b : Fin n → E) (g : E → Matrix (Fin n) (Fin n) ℝ)
    (x : E) (k i j : Fin n) : ℝ :=
  (1 / 2) * ∑ l, (g x)⁻¹ k l *
    (partialDeriv b i (fun y ↦ g y l j) x + partialDeriv b j (fun y ↦ g y l i) x -
      partialDeriv b l (fun y ↦ g y i j) x)

/-- The coordinate Ricci tensor, with convention $R_{ij}=\partial_k\Gamma^k_{ij}
-\partial_j\Gamma^k_{ik}+\Gamma^k_{kl}\Gamma^l_{ij}-\Gamma^k_{jl}\Gamma^l_{ik}$. -/
def ricci (b : Fin n → E) (g : E → Matrix (Fin n) (Fin n) ℝ)
    (x : E) (i j : Fin n) : ℝ :=
  ∑ k, (partialDeriv b k (fun y ↦ christoffel b g y k i j) x -
    partialDeriv b j (fun y ↦ christoffel b g y k i k) x +
    ∑ l, (christoffel b g x k k l * christoffel b g x l i j -
      christoffel b g x k j l * christoffel b g x l i k))

/-- Metric trace of a covariant two-tensor in coordinates. -/
def metricTrace (g A : Matrix (Fin n) (Fin n) ℝ) : ℝ :=
  ∑ i, ∑ j, g⁻¹ i j * A i j

/-- Metric contraction of a covariant two-tensor with itself. -/
def metricNormSq (g A : Matrix (Fin n) (Fin n) ℝ) : ℝ :=
  ∑ i, ∑ j, ∑ k, ∑ l, g⁻¹ i k * g⁻¹ j l * A i j * A k l

/-- The scalar curvature in coordinates. -/
def scalarCurvature (b : Fin n → E) (g : E → Matrix (Fin n) (Fin n) ℝ) (x : E) : ℝ :=
  metricTrace (g x) (Matrix.of (ricci b g x))

/-- The covariant derivative $D_l K_{ij}$ of a covariant two-tensor. -/
def covariantDerivative (b : Fin n → E) (g K : E → Matrix (Fin n) (Fin n) ℝ)
    (x : E) (l i j : Fin n) : ℝ :=
  partialDeriv b l (fun y ↦ K y i j) x -
    ∑ a, (christoffel b g x a l i * K x a j + christoffel b g x a l j * K x i a)

/-- The vacuum Hamiltonian and momentum constraints on a Riemannian metric `g` and
second fundamental form `K`, equations (8) and (9) of Ringström's review. -/
def VacuumConstraints (b : Fin n → E) (g K : E → Matrix (Fin n) (Fin n) ℝ)
    (x : E) : Prop :=
  scalarCurvature b g x - metricNormSq (g x) (K x) + (metricTrace (g x) (K x)) ^ 2 = 0 ∧
  ∀ i, (∑ j, ∑ l, (g x)⁻¹ j l * covariantDerivative b g K x l i j) -
    partialDeriv b i (fun y ↦ metricTrace (g y) (K y)) x = 0

@[simp]
theorem christoffel_const (b : Fin n → E) (A : Matrix (Fin n) (Fin n) ℝ)
    (x : E) (k i j : Fin n) :
    christoffel b (fun _ ↦ A) x k i j = 0 := by
  simp [christoffel, partialDeriv]

@[simp]
theorem ricci_const (b : Fin n → E) (A : Matrix (Fin n) (Fin n) ℝ)
    (x : E) (i j : Fin n) :
    ricci b (fun _ ↦ A) x i j = 0 := by
  simp [ricci, partialDeriv]

/-- Flat initial data with a zero second fundamental form satisfy the vacuum constraints. -/
theorem vacuumConstraints_const_zero (b : Fin n → E)
    (A : Matrix (Fin n) (Fin n) ℝ) (x : E) :
    VacuumConstraints b (fun _ ↦ A) (fun _ ↦ 0) x := by
  simp [VacuumConstraints, scalarCurvature, metricTrace, metricNormSq,
    covariantDerivative, partialDeriv]

end Coordinates

section Tensor

variable {E H : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [TopologicalSpace H]

/-- A field of bilinear forms on the tangent spaces of a manifold. -/
abbrev CovariantTwoTensor (I : ModelWithCorners ℝ E H) (M : Type*)
    [TopologicalSpace M] [ChartedSpace H M] :=
  (x : M) → TangentSpace I x →ₗ[ℝ] TangentSpace I x →ₗ[ℝ] ℝ

variable {I : ModelWithCorners ℝ E H} {M : Type*}
    [TopologicalSpace M] [ChartedSpace H M]

/-- A covariant two-tensor evaluated on coordinate vectors in the chart at `c`. -/
def CovariantTwoTensor.chartEntry (g : CovariantTwoTensor I M) (c : M) (z u v : E) : ℝ :=
  let ψ : E → M := (extChartAt I c).symm
  let dψ := mfderivWithin 𝓘(ℝ, E) I ψ (Set.range I) z
  g (ψ z) (dψ u) (dψ v)

@[simp]
theorem CovariantTwoTensor.chartEntry_self (g : CovariantTwoTensor 𝓘(ℝ, E) E)
    (c z u v : E) : g.chartEntry c z u v = g z u v := by
  simp [chartEntry, mfderiv_id]
  rfl

/-- Matrix of a covariant two-tensor in a chart and coordinate frame. -/
def CovariantTwoTensor.chartMatrix {n : ℕ} (g : CovariantTwoTensor I M)
    (b : Fin n → E) (c : M) (z : E) : Matrix (Fin n) (Fin n) ℝ :=
  Matrix.of (fun i j ↦ g.chartEntry c z (b i) (b j))

/-- Regularity of the local coordinate coefficients of a covariant two-tensor. -/
def CovariantTwoTensor.IsRegular (g : CovariantTwoTensor I M) (r : ℕ∞ω) : Prop :=
  ∀ (c : M) (u v : E), ContDiffOn ℝ r (fun z ↦ g.chartEntry c z u v)
    (extChartAt I c).target

/-- A symmetric bilinear form at every tangent space. -/
def CovariantTwoTensor.IsSymmetric (g : CovariantTwoTensor I M) : Prop :=
  ∀ x u v, g x u v = g x v u

/-- A positive definite bilinear form at every tangent space. -/
def CovariantTwoTensor.IsPositiveDefinite (g : CovariantTwoTensor I M) : Prop :=
  ∀ x (v : TangentSpace I x), v ≠ 0 → 0 < g x v v

end Tensor

end LorentzianGeometry
