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
# Pólya's conjecture on Dirichlet Laplacian eigenvalues

Let $Omega subset mathbb{R}^d$ ($d ge 1$) be a bounded nonempty open set, and let
$0 < lambda_1(Omega) le lambda_2(Omega) le cdots$ be the eigenvalues of the Dirichlet
Laplacian $-Delta$ on $Omega$, counted with multiplicity and characterized variationally via the
Courant–Fischer–Weyl min-max principle over $C_c^infty(Omega)$.

**Pólya's conjecture** (1954) asserts that for every $k ge 1$,
$$lambda_k(Omega) ge rac{4pi^2}{(omega_d cdot |Omega|)^{2/d}} , k^{2/d},$$
where $omega_d = operatorname{vol}(B_d(0, 1))$ is the volume of the $d$-dimensional unit ball and
$|Omega|$ is the Lebesgue measure of $Omega$.

Pólya (1961) proved the conjecture for all domains that tile $mathbb{R}^d$ by translations, and
Filonov–Levitin–Polterovich–Sher (2023) proved it for Euclidean balls; it remains open for general
bounded open domains in dimension $d ge 2$.

*References:*
* [Wikipedia](https://en.wikipedia.org/wiki/Weyl_law#P%C3%B3lya's_conjecture)
* [Po54] G. Pólya, *Mathematics and Plausible Reasoning*, Princeton University Press (1954).
* [Po61] G. Pólya, *On the eigenvalues of vibrating membranes*, Proc. London Math. Soc. (3) 11
  (1961), 419–433.
* [FLPS23] N. Filonov, M. Levitin, I. Polterovich, and D. A. Sher, *Pólya's conjecture for
  Euclidean balls*, Invent. Math. 234 (2023), 129–169.
-/

@[expose] public section

open MeasureTheory

namespace PolyaEigenvalueConjecture

/-- The real vector space $C_c^infty(Omega)$ of smooth, compactly supported real-valued functions
whose topological support is contained in $Omega subseteq mathbb{R}^d$. -/
def testFunctions {d : ℕ} (Ω : Set (EuclideanSpace ℝ (Fin d))) :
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

/-- The Dirichlet energy $mathcal{E}(u) = int_{mathbb{R}^d} |
abla u(x)|_2^2 , dx$. -/
noncomputable def dirichletEnergy {d : ℕ} (u : EuclideanSpace ℝ (Fin d) → ℝ) : ℝ :=
  ∫ x : EuclideanSpace ℝ (Fin d), ∑ i : Fin d, (fderiv ℝ u x (EuclideanSpace.single i 1)) ^ 2

/-- The squared $L^2$-norm $|u|_{L^2}^2 = int_{mathbb{R}^d} u(x)^2 , dx$. -/
noncomputable def l2NormSq {d : ℕ} (u : EuclideanSpace ℝ (Fin d) → ℝ) : ℝ :=
  ∫ x : EuclideanSpace ℝ (Fin d), (u x) ^ 2

/-- The Rayleigh quotient $R(u) = mathcal{E}(u) / |u|_{L^2}^2$. -/
noncomputable def rayleighQuotient {d : ℕ} (u : EuclideanSpace ℝ (Fin d) → ℝ) : ℝ :=
  dirichletEnergy u / l2NormSq u

/-- The $k$-th Dirichlet eigenvalue $lambda_k(Omega)$ of $-Delta$ on $Omega$, defined via the
Courant–Fischer–Weyl min-max principle over $k$-dimensional subspaces of $C_c^infty(Omega)$. -/
noncomputable def dirichletEigenvalue {d : ℕ} (Ω : Set (EuclideanSpace ℝ (Fin d))) (k : ℕ) : ℝ :=
  sInf { Λ : ℝ | ∃ W : Submodule ℝ (EuclideanSpace ℝ (Fin d) → ℝ),
    W ≤ testFunctions Ω ∧
    Module.finrank ℝ W = k ∧
    Λ = sSup { r : ℝ | ∃ u ∈ W, u ≠ 0 ∧ rayleighQuotient u = r } }

/-- **Pólya's Conjecture** (Pólya, 1954).
For every dimension $d ge 1$, every bounded nonempty open set $Omega subset mathbb{R}^d$, and
every $k ge 1$,
$$lambda_k(Omega) ge rac{4pi^2}{(omega_d cdot |Omega|)^{2/d}} , k^{2/d}.$$ -/
@[category research open, AMS 35 58]
theorem polya_eigenvalue_conjecture {d : ℕ} (hd : 1 ≤ d)
    (Ω : Set (EuclideanSpace ℝ (Fin d))) (hopen : IsOpen Ω) (hbdd : Bornology.IsBounded Ω)
    (hne : Ω.Nonempty) (k : ℕ) (hk : 1 ≤ k) :
    (4 * Real.pi ^ 2) /
        (((volume (Metric.ball (0 : EuclideanSpace ℝ (Fin d)) 1)).toReal *
          (volume Ω).toReal) ^ ((2 : ℝ) / (d : ℝ))) *
      (k : ℝ) ^ ((2 : ℝ) / (d : ℝ)) ≤ dirichletEigenvalue Ω k := by
  sorry

/-- The Dirichlet energy is always nonnegative. -/
@[category test, AMS 35 58]
theorem dirichletEnergy_nonneg {d : ℕ} (u : EuclideanSpace ℝ (Fin d) → ℝ) :
    0 ≤ dirichletEnergy u := by
  unfold dirichletEnergy
  exact integral_nonneg fun x => Finset.sum_nonneg fun i _ => sq_nonneg _

/-- The squared $L^2$-norm is always nonnegative. -/
@[category test, AMS 35 58]
theorem l2NormSq_nonneg {d : ℕ} (u : EuclideanSpace ℝ (Fin d) → ℝ) :
    0 ≤ l2NormSq u := by
  unfold l2NormSq
  exact integral_nonneg fun x => sq_nonneg _

/-- The Rayleigh quotient is always nonnegative. -/
@[category test, AMS 35 58]
theorem rayleighQuotient_nonneg {d : ℕ} (u : EuclideanSpace ℝ (Fin d) → ℝ) :
    0 ≤ rayleighQuotient u :=
  div_nonneg (dirichletEnergy_nonneg u) (l2NormSq_nonneg u)

/-- Every Dirichlet eigenvalue $lambda_k(Omega)$ is nonnegative. -/
@[category test, AMS 35 58]
theorem dirichletEigenvalue_nonneg {d : ℕ} (Ω : Set (EuclideanSpace ℝ (Fin d))) (k : ℕ) :
    0 ≤ dirichletEigenvalue Ω k := by
  unfold dirichletEigenvalue
  apply Real.sInf_nonneg
  rintro Λ ⟨W, -, -, rfl⟩
  apply Real.sSup_nonneg
  rintro r ⟨u, -, -, rfl⟩
  exact rayleighQuotient_nonneg u

/-- The test function space $C_c^infty(Omega)$ is monotone in the domain $Omega$. -/
@[category test, AMS 35 58]
theorem testFunctions_mono {d : ℕ} {Ω₁ Ω₂ : Set (EuclideanSpace ℝ (Fin d))} (h : Ω₁ ⊆ Ω₂) :
    testFunctions Ω₁ ≤ testFunctions Ω₂ := by
  rintro u ⟨hdiff, hsupp, hsub⟩
  exact ⟨hdiff, hsupp, hsub.trans h⟩

/-- The Rayleigh quotient is invariant under nonzero scalar multiplication. -/
@[category test, AMS 35 58]
theorem rayleighQuotient_smul {d : ℕ} {c : ℝ} (hc : c ≠ 0)
    (u : EuclideanSpace ℝ (Fin d) → ℝ) :
    rayleighQuotient (c • u) = rayleighQuotient u := by
  have hE : dirichletEnergy (c • u) = c ^ 2 * dirichletEnergy u := by
    unfold dirichletEnergy
    have hfun : (fun x => ∑ i : Fin d, (fderiv ℝ (c • u) x (EuclideanSpace.single i 1)) ^ 2) =
        (fun x => c ^ 2 * ∑ i : Fin d, (fderiv ℝ u x (EuclideanSpace.single i 1)) ^ 2) := by
      funext x
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun i _ => ?_
      by_cases hu : DifferentiableAt ℝ u x
      · rw [fderiv_const_smul hu, smul_apply, smul_eq_mul, mul_pow]
      · have hcu : ¬ DifferentiableAt ℝ (c • u) x := by
          intro h
          have h1 := h.const_smul c⁻¹
          have heq : c⁻¹ • (c • u) = u := by
            funext y
            simp [hc]
          rw [heq] at h1
          exact hu h1
        rw [fderiv_zero_of_not_differentiableAt hu, fderiv_zero_of_not_differentiableAt hcu]
        simp
    rw [hfun, integral_const_mul]
  have hL : l2NormSq (c • u) = c ^ 2 * l2NormSq u := by
    unfold l2NormSq
    have hfun : (fun x => ((c • u) x) ^ 2) = (fun x => c ^ 2 * (u x) ^ 2) := by
      funext x
      simp [mul_pow]
    rw [hfun, integral_const_mul]
  unfold rayleighQuotient
  rw [hE, hL, mul_div_mul_left _ _ (pow_ne_zero 2 hc)]

end PolyaEigenvalueConjecture
