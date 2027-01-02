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
# The three-dimensional Lieb--Thirring conjecture

Let $\psi_1,\ldots,\psi_N$ be $L^2$-orthonormal functions on $\mathbb{R}^3$, and write
$\rho = \sum_j |\psi_j|^2$ for their total density. The dual form of the Lieb--Thirring inequality
bounds the kinetic energy from below by a multiple of $\int \rho^{5/3}$. The three-dimensional
Lieb--Thirring conjecture asserts that the optimal constant is the semiclassical Thomas--Fermi
constant
$$K_3^{\mathrm{cl}} = \frac{3}{5}(6\pi^2)^{2/3}.$$
This constant is dual to the semiclassical eigenvalue constant $L_{1,3}^{\mathrm{cl}} = 1/(15\pi^2)$.

Lieb and Thirring proved the inequality with a non-optimal constant. Frank, Hundertmark, Jex and
Nam proved that the optimal eigenvalue constant is at most $1.456$ times the semiclassical
constant. Read and Schulz improved the ratio to $2/\sqrt{3}$. The sharp ratio $1$, recorded as
AIM Problem \#018, remains open.

*References:*
- [LT76] E. H. Lieb and W. E. Thirring, *Inequalities for the moments of the eigenvalues of the
  Schrödinger Hamiltonian and their relation to Sobolev inequalities*, Studies in Mathematical
  Physics, Princeton University Press, 1976, 269–303.
- [FHJN21] R. L. Frank, D. Hundertmark, M. Jex and P. T. Nam, *The Lieb--Thirring inequality
  revisited*, J. Eur. Math. Soc. **23** (2021), 2583–2600.
- [RS26] L. Read and M. R. Schulz, *The sharp one-dimensional Lieb--Thirring inequality for the
  sum of eigenvalues*, arXiv:2609.10478, 2026.
- [AIM] AIM Problem \#018, *Semiclassical constant for the eigenvalue sum in three dimensions*.

*AMS classification:* 35P15, 81Q10.
-/

@[expose] public section

open MeasureTheory
open scoped ContDiff

namespace LiebThirring3DConjecture

/-- The semiclassical Thomas--Fermi constant $K_3^{\mathrm{cl}} = \frac{3}{5}(6\pi^2)^{2/3}$. -/
noncomputable def thomasFermiConstant3D : ℝ :=
  (3 / 5) * (6 * Real.pi ^ 2) ^ ((2 : ℝ) / 3)

/-- The total density $\rho_\psi(x) = \sum_j |\psi_j(x)|^2$. -/
noncomputable def totalDensity {N : ℕ}
    (ψ : Fin N → EuclideanSpace ℝ (Fin 3) → ℂ) (x : EuclideanSpace ℝ (Fin 3)) : ℝ :=
  ∑ j, ‖ψ j x‖ ^ 2

/-- The squared Euclidean gradient $|\nabla \psi(x)|^2$, written as the sum of the squared norms
of the three partial derivatives. -/
noncomputable def gradientNormSq (ψ : EuclideanSpace ℝ (Fin 3) → ℂ)
    (x : EuclideanSpace ℝ (Fin 3)) : ℝ :=
  ∑ k : Fin 3, ‖fderiv ℝ ψ x (EuclideanSpace.single k 1)‖ ^ 2

/-- The total kinetic energy $T(\psi) = \sum_j \int |\nabla \psi_j|^2$. -/
noncomputable def kineticEnergy {N : ℕ}
    (ψ : Fin N → EuclideanSpace ℝ (Fin 3) → ℂ) : ℝ :=
  ∑ j, ∫ x, gradientNormSq (ψ j) x

/-- The family is $L^2$-orthonormal. -/
def IsL2Orthonormal {N : ℕ} (ψ : Fin N → EuclideanSpace ℝ (Fin 3) → ℂ) : Prop :=
  ∀ i j, ∫ x, ψ i x * star (ψ j x) = if i = j then 1 else 0

/-- The semiclassical constant is positive. -/
@[category test, AMS 35]
theorem thomasFermiConstant3D_pos : 0 < thomasFermiConstant3D := by
  have hbase : 0 < (6 : ℝ) * Real.pi ^ 2 := by positivity
  have hpow : 0 < ((6 : ℝ) * Real.pi ^ 2) ^ ((2 : ℝ) / 3) :=
    Real.rpow_pos_of_pos hbase _
  exact mul_pos (by norm_num) hpow

/-- The total density is nonnegative. -/
@[category test, AMS 35]
theorem totalDensity_nonneg {N : ℕ} (ψ : Fin N → EuclideanSpace ℝ (Fin 3) → ℂ)
    (x : EuclideanSpace ℝ (Fin 3)) :
    0 ≤ totalDensity ψ x :=
  Finset.sum_nonneg fun _ _ => by positivity

/-- The kinetic energy is nonnegative. -/
@[category test, AMS 35]
theorem kineticEnergy_nonneg {N : ℕ} (ψ : Fin N → EuclideanSpace ℝ (Fin 3) → ℂ) :
    0 ≤ kineticEnergy ψ :=
  Finset.sum_nonneg fun _ _ => integral_nonneg fun _ => by
    exact Finset.sum_nonneg fun _ _ => by positivity

/-- For the empty family both sides of the Lieb--Thirring inequality vanish. -/
@[category test, AMS 35]
theorem lieb_thirring_3d_zero
    (ψ : Fin 0 → EuclideanSpace ℝ (Fin 3) → ℂ) :
    thomasFermiConstant3D * ∫ x, totalDensity ψ x ^ ((5 : ℝ) / 3) ≤ kineticEnergy ψ := by
  have hdens : totalDensity ψ = 0 := by
    ext x
    simp [totalDensity]
  have hkin : kineticEnergy ψ = 0 := by
    simp [kineticEnergy]
  have hpow : (fun x => totalDensity ψ x ^ ((5 : ℝ) / 3)) = 0 := by
    ext x
    simp [hdens, Real.zero_rpow (by norm_num : ((5 : ℝ) / 3) ≠ 0)]
  simp [hpow, hkin]

/-- A normalized bump function satisfies the hypotheses of the conjecture for `N = 1`. This needs
`ContDiff ℝ ∞`: only the zero function is both analytic and compactly supported. -/
@[category test, AMS 35]
theorem exists_smooth_compactSupport_isL2Orthonormal :
    ∃ ψ : Fin 1 → EuclideanSpace ℝ (Fin 3) → ℂ,
      (∀ i, ContDiff ℝ ∞ (ψ i) ∧ HasCompactSupport (ψ i)) ∧ IsL2Orthonormal ψ := by
  let f : ContDiffBump (0 : EuclideanSpace ℝ (Fin 3)) := ⟨1, 2, one_pos, one_lt_two⟩
  have hf : Continuous fun x ↦ f x ^ 2 := f.continuous.pow 2
  have hI : 0 < ∫ x, f x ^ 2 := by
    refine hf.integral_pos_of_hasCompactSupport_nonneg_ne_zero
      (f.hasCompactSupport.comp_left (g := (· ^ 2)) (by simp)) (fun x ↦ sq_nonneg _) (x := 0) ?_
    simp [f.one_of_mem_closedBall (Metric.mem_closedBall_self f.rIn_pos.le)]
  refine ⟨fun _ x ↦ ((√(∫ x, f x ^ 2))⁻¹ * f x : ℝ), fun _ ↦ ⟨?_, ?_⟩, fun i j ↦ ?_⟩
  · exact Complex.ofRealCLM.contDiff.comp (contDiff_const.mul f.contDiff)
  · exact f.hasCompactSupport.comp_left (g := fun y ↦ (((√(∫ x, f x ^ 2))⁻¹ * y : ℝ) : ℂ)) (by simp)
  · simp only [Subsingleton.elim i j, ite_true, Complex.star_def, Complex.conj_ofReal,
      ← Complex.ofReal_mul, integral_complex_ofReal]
    rw [show (fun x ↦ (√(∫ x, f x ^ 2))⁻¹ * f x * ((√(∫ x, f x ^ 2))⁻¹ * f x)) =
        fun x ↦ (∫ x, f x ^ 2)⁻¹ * f x ^ 2 by
      ext x; rw [mul_mul_mul_comm, ← mul_inv, Real.mul_self_sqrt hI.le, ← sq]]
    rw [integral_const_mul, inv_mul_cancel₀ hI.ne', Complex.ofReal_one]

/-- The kinetic constant is dual to $L_{1,3}^{\mathrm{cl}} = 1/(15\pi^2)$. -/
@[category test, AMS 35]
theorem dual_constant_identity :
    (3 / 5 : ℝ) * (2 / (5 * (1 / (15 * Real.pi ^ 2)))) ^ ((2 : ℝ) / 3) =
      thomasFermiConstant3D := by
  have hpi : Real.pi ≠ 0 := Real.pi_ne_zero
  have hinner : (2 : ℝ) / (5 * (1 / (15 * Real.pi ^ 2))) = 6 * Real.pi ^ 2 := by
    field_simp
    ring
  rw [thomasFermiConstant3D, hinner]

/--
The three-dimensional Lieb--Thirring conjecture. For every $L^2$-orthonormal family of smooth
compactly supported functions on $\mathbb{R}^3$,
$K_3^{\mathrm{cl}} \int \rho^{5/3} \le T(\psi)$.
-/
@[category research open, AMS 35]
theorem lieb_thirring_3d_conjecture :
    ∀ (N : ℕ) (ψ : Fin N → EuclideanSpace ℝ (Fin 3) → ℂ),
      (∀ i, ContDiff ℝ ∞ (ψ i) ∧ HasCompactSupport (ψ i)) →
        IsL2Orthonormal ψ →
          thomasFermiConstant3D * ∫ x, totalDensity ψ x ^ ((5 : ℝ) / 3) ≤
            kineticEnergy ψ := by
  sorry

end LiebThirring3DConjecture
