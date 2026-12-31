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

public import Mathlib.Analysis.Calculus.ContDiff.Operations
public import Mathlib.Analysis.Calculus.Gradient.Basic
public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.LinearAlgebra.Dimension.Finrank
public import Mathlib.MeasureTheory.Integral.Bochner.Set
public import Mathlib.Topology.MetricSpace.Lipschitz
public import Mathlib.Analysis.Calculus.FDeriv.Mul
public import Mathlib.MeasureTheory.Measure.Haar.InnerProductSpace
public import Mathlib.MeasureTheory.Measure.Lebesgue.Basic

@[expose] public section

/-!
# Rayleigh quotient and variational Laplacian eigenvalues on Euclidean domains

This file defines the Rayleigh quotient on a domain $\Omega \subseteq \mathbb{R}^d$ using Mathlib's
`gradient`, together with the variational Dirichlet and Neumann Laplacian eigenvalues via the
Courant–Fischer–Weyl min-max principle.
-/

open MeasureTheory
open scoped ContDiff

namespace Spectral

variable {d : ℕ}

/-- The Rayleigh quotient $R_\Omega(u) = \frac{\int_\Omega \|\nabla u(x)\|^2 \, dx}{\int_\Omega u(x)^2 \, dx}$
on a domain $\Omega \subseteq \mathbb{R}^d$. -/
noncomputable def rayleighQuotient (Ω : Set (EuclideanSpace ℝ (Fin d)))
    (u : EuclideanSpace ℝ (Fin d) → ℝ) : ℝ :=
  (∫ x in Ω, ‖gradient u x‖ ^ 2) / ∫ x in Ω, u x ^ 2

/-- The real vector space $C_c^\infty(\Omega)$ of smooth, compactly supported real-valued functions
whose topological support is contained in $\Omega \subseteq \mathbb{R}^d$. -/
def dirichletTestFunctions (Ω : Set (EuclideanSpace ℝ (Fin d))) :
    Submodule ℝ (EuclideanSpace ℝ (Fin d) → ℝ) where
  carrier := { u | ContDiff ℝ (⊤ : ℕ∞) u ∧ HasCompactSupport u ∧ tsupport u ⊆ Ω }
  zero_mem' := ⟨contDiff_const, HasCompactSupport.zero, by simp⟩
  add_mem' := by
    rintro u v ⟨hu_diff, hu_supp, hu_sub⟩ ⟨hv_diff, hv_supp, hv_sub⟩
    exact ⟨hu_diff.add hv_diff, hu_supp.add hv_supp,
      (tsupport_add (f := u) (g := v)).trans (Set.union_subset hu_sub hv_sub)⟩
  smul_mem' := by
    rintro c u ⟨hu_diff, hu_supp, hu_sub⟩
    exact ⟨hu_diff.const_smul c, hu_supp.smul_left,
      (tsupport_smul_subset_right (fun _ => c) u).trans hu_sub⟩

/-- A subspace of smooth functions on which $u \mapsto \int_\Omega u^2$ is positive definite after
restriction to $\Omega$. -/
def IsNeumannTestSpace (Ω : Set (EuclideanSpace ℝ (Fin d)))
    (W : Submodule ℝ (EuclideanSpace ℝ (Fin d) → ℝ)) : Prop :=
  (∀ u ∈ W, ContDiff ℝ (⊤ : ℕ∞) u) ∧
    ∀ u ∈ W, u =ᵐ[volume.restrict Ω] 0 → u = 0

/-- The $k$-th Dirichlet eigenvalue $\lambda_k(\Omega)$ ($k \ge 1$) of $-\Delta$ on $\Omega$,
defined via the Courant–Fischer–Weyl min-max principle over $k$-dimensional subspaces of
$C_c^\infty(\Omega)$. -/
noncomputable def dirichletEigenvalue (Ω : Set (EuclideanSpace ℝ (Fin d))) (k : ℕ) : ℝ :=
  sInf { Λ : ℝ | ∃ W : Submodule ℝ (EuclideanSpace ℝ (Fin d) → ℝ),
    W ≤ dirichletTestFunctions Ω ∧
    Module.finrank ℝ W = k ∧
    Λ = sSup { r : ℝ | ∃ u ∈ W, u ≠ 0 ∧ rayleighQuotient Ω u = r } }

/-- The $k$-th Neumann eigenvalue $\mu_k(\Omega)$ ($k \ge 0$, with $\mu_0(\Omega) = 0$) of
$-\Delta$ on $\Omega$, defined via the Courant–Fischer–Weyl min-max principle over
$(k + 1)$-dimensional Neumann test spaces of globally smooth functions. On bounded open sets with
Lipschitz boundary, the restrictions of globally smooth functions are dense in $H^1(\Omega)$, so
this agrees with the usual Neumann spectrum; without boundary regularity it can differ, for
example on a domain with an interior slit. -/
noncomputable def neumannEigenvalue (Ω : Set (EuclideanSpace ℝ (Fin d))) (k : ℕ) : ℝ :=
  sInf { Λ : ℝ | ∃ W : Submodule ℝ (EuclideanSpace ℝ (Fin d) → ℝ),
    Module.finrank ℝ W = k + 1 ∧ IsNeumannTestSpace Ω W ∧
      ∀ u ∈ W, u ≠ 0 → rayleighQuotient Ω u ≤ Λ }

/-- The Rayleigh quotient is always nonnegative. -/
theorem rayleighQuotient_nonneg (Ω : Set (EuclideanSpace ℝ (Fin d)))
    (u : EuclideanSpace ℝ (Fin d) → ℝ) :
    0 ≤ rayleighQuotient Ω u :=
  div_nonneg (integral_nonneg fun _ => sq_nonneg _) (integral_nonneg fun _ => sq_nonneg _)

/-- Every Dirichlet eigenvalue $\lambda_k(\Omega)$ is nonnegative. -/
theorem dirichletEigenvalue_nonneg (Ω : Set (EuclideanSpace ℝ (Fin d))) (k : ℕ) :
    0 ≤ dirichletEigenvalue Ω k := by
  unfold dirichletEigenvalue
  apply Real.sInf_nonneg
  rintro Λ ⟨W, -, -, rfl⟩
  apply Real.sSup_nonneg
  rintro r ⟨u, -, -, rfl⟩
  exact rayleighQuotient_nonneg Ω u

/-- Every Neumann eigenvalue $\mu_k(\Omega)$ is nonnegative. -/
theorem neumannEigenvalue_nonneg (Ω : Set (EuclideanSpace ℝ (Fin d))) (k : ℕ) :
    0 ≤ neumannEigenvalue Ω k := by
  refine Real.sInf_nonneg ?_
  rintro Λ ⟨W, hdim, -, hbound⟩
  have hWne : W ≠ ⊥ := by
    intro hbot
    have hzero : Module.finrank ℝ W = 0 := by rw [hbot, finrank_bot]
    omega
  obtain ⟨u, hu, hu0⟩ := Submodule.exists_mem_ne_zero_of_ne_bot hWne
  exact (rayleighQuotient_nonneg Ω u).trans (hbound u hu hu0)

/-- The test function space $C_c^\infty(\Omega)$ is monotone in the domain $\Omega$. -/
theorem dirichletTestFunctions_mono {Ω₁ Ω₂ : Set (EuclideanSpace ℝ (Fin d))} (h : Ω₁ ⊆ Ω₂) :
    dirichletTestFunctions Ω₁ ≤ dirichletTestFunctions Ω₂ := by
  rintro u ⟨hdiff, hsupp, hsub⟩
  exact ⟨hdiff, hsupp, hsub.trans h⟩

/-- The Rayleigh quotient is invariant under nonzero scalar multiplication. -/
theorem rayleighQuotient_smul (Ω : Set (EuclideanSpace ℝ (Fin d))) {c : ℝ} (hc : c ≠ 0)
    (u : EuclideanSpace ℝ (Fin d) → ℝ) :
    rayleighQuotient Ω (c • u) = rayleighQuotient Ω u := by
  have hnum : ∫ x in Ω, ‖gradient (c • u) x‖ ^ 2 = c ^ 2 * ∫ x in Ω, ‖gradient u x‖ ^ 2 := by
    have hfun : (fun x => ‖gradient (c • u) x‖ ^ 2) = fun x => c ^ 2 * ‖gradient u x‖ ^ 2 := by
      funext x
      by_cases hu : DifferentiableAt ℝ u x
      · simp only [gradient, fderiv_const_smul hu, map_smul, norm_smul, Real.norm_eq_abs,
          mul_pow, sq_abs]
      · have hcu : ¬ DifferentiableAt ℝ (c • u) x := by
          intro h
          have h1 := h.const_smul c⁻¹
          have heq : c⁻¹ • (c • u) = u := by funext y; simp [hc]
          rw [heq] at h1
          exact hu h1
        simp [gradient, fderiv_zero_of_not_differentiableAt hu,
          fderiv_zero_of_not_differentiableAt hcu]
    rw [hfun, integral_const_mul]
  have hden : ∫ x in Ω, (c • u) x ^ 2 = c ^ 2 * ∫ x in Ω, u x ^ 2 := by
    have hfun : (fun x => ((c • u) x) ^ 2) = fun x => c ^ 2 * u x ^ 2 := by
      funext x; simp [mul_pow]
    rw [hfun, integral_const_mul]
  unfold rayleighQuotient
  rw [hnum, hden, mul_div_mul_left _ _ (pow_ne_zero 2 hc)]

/-- A set $\Omega \subseteq \mathbb{R}^d$ has a **Lipschitz boundary** if around every boundary
point $x \in \partial \Omega$ there is an open ball $B(x, r)$, an orthogonal transformation $T$,
a coordinate direction $i$, and a Lipschitz function $\varphi$ depending only on the remaining
$d - 1$ coordinates such that $\Omega \cap B(x, r)$ is the strict epigraph of $\varphi$ in the
rotated coordinates. -/
def HasLipschitzBoundary (Ω : Set (EuclideanSpace ℝ (Fin d))) : Prop :=
  ∀ x ∈ frontier Ω, ∃ (r : ℝ) (_ : 0 < r)
    (T : EuclideanSpace ℝ (Fin d) ≃ₗᵢ[ℝ] EuclideanSpace ℝ (Fin d))
    (i : Fin d) (φ : EuclideanSpace ℝ (Fin d) → ℝ),
    (∃ K : NNReal, LipschitzWith K φ) ∧
    (∀ y z, (∀ j ≠ i, y j = z j) → φ y = φ z) ∧
    ∀ p ∈ Metric.ball x r, p ∈ Ω ↔ φ (T (p - x)) < T (p - x) i

/-- The second Neumann eigenvalue $\mu_1(\Omega)$, counted with multiplicity, of a bounded open
set $\Omega \subseteq \mathbb{R}^d$, defined as the infimum of the Rayleigh quotient over smooth
functions with zero mean on $\Omega$ that are not almost everywhere zero on $\Omega$. It is the
first positive Neumann eigenvalue only for connected domains with sufficient boundary regularity:
on two intervals with disjoint closures, a smooth function that is constant on each interval with
opposite weighted means has Rayleigh quotient zero, so this eigenvalue is zero. -/
noncomputable def secondNeumannEigenvalue (Ω : Set (EuclideanSpace ℝ (Fin d))) : ℝ :=
  sInf {q | ∃ f : EuclideanSpace ℝ (Fin d) → ℝ, ContDiff ℝ (⊤ : ℕ∞) f ∧ ∫ x in Ω, f x = 0 ∧
    ¬ (f =ᵐ[volume.restrict Ω] 0) ∧ q = rayleighQuotient Ω f}

end Spectral
