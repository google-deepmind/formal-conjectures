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
# The higher-dimensional Khavinson--Shapiro conjecture

A bounded domain $\Omega \subset \mathbb{R}^d$ has the polynomial Dirichlet property when every
polynomial agrees on $\partial\Omega$ with a harmonic polynomial. Ellipsoids have this property by
Fischer's theorem. Khavinson and Shapiro conjectured that no other bounded domains do.

Shao and Zhan posted a preprint in August 2026 claiming the planar case for bounded domains whose
boundary is a finite union of pairwise disjoint Jordan curves [SZ26, Theorem 1.1]; this does not
cover arbitrary bounded planar domains. The conjecture in dimensions $d \ge 3$ remains open.

*References:*
- [KS92] D. Khavinson and H. S. Shapiro, *Dirichlet's problem when the data is an entire
  function*, Bull. London Math. Soc. **24** (1992), 456–468.
  [doi:10.1112/blms/24.5.456](https://doi.org/10.1112/blms/24.5.456)
- [SZ26] F. Shao and W. Zhan, *Proof of the planar Khavinson--Shapiro conjecture*,
  [arXiv:2608.29909](https://arxiv.org/abs/2608.29909), 2026.
- [Render] H. Render, *Real Bargmann spaces, Fischer decompositions, and sets of uniqueness for
  polyharmonic functions*, Duke Math. J. **142** (2008), 313–352.
  [doi:10.1215/00127094-2008-008](https://doi.org/10.1215/00127094-2008-008)

*AMS classification:* 31B05, 35J05.
-/

@[expose] public section

open MvPolynomial

namespace KhavinsonShapiroConjecture

/-- The Laplacian of a polynomial, $\sum_i \partial_i^2 p$. -/
noncomputable def laplacian {d : ℕ} (p : MvPolynomial (Fin d) ℝ) : MvPolynomial (Fin d) ℝ :=
  ∑ i : Fin d, pderiv i (pderiv i p)

/-- A polynomial is harmonic when its Laplacian vanishes. -/
def IsHarmonicPolynomial {d : ℕ} (p : MvPolynomial (Fin d) ℝ) : Prop :=
  laplacian p = 0

/-- Evaluation of a polynomial at a point of Euclidean space. -/
noncomputable def evalPoint {d : ℕ} (x : EuclideanSpace ℝ (Fin d))
    (p : MvPolynomial (Fin d) ℝ) : ℝ :=
  eval (fun i => x i) p

/-- Every polynomial agrees on the frontier of $\Omega$ with a harmonic polynomial. -/
def HasPolynomialDirichletProperty {d : ℕ} (Ω : Set (EuclideanSpace ℝ (Fin d))) : Prop :=
  ∀ f : MvPolynomial (Fin d) ℝ, ∃ u : MvPolynomial (Fin d) ℝ,
    IsHarmonicPolynomial u ∧ ∀ x ∈ frontier Ω, evalPoint x u = evalPoint x f

/-- An open ellipsoid is the image of the open unit ball under an invertible affine map. -/
def IsOpenEllipsoid {d : ℕ} (Ω : Set (EuclideanSpace ℝ (Fin d))) : Prop :=
  ∃ (T : EuclideanSpace ℝ (Fin d) ≃L[ℝ] EuclideanSpace ℝ (Fin d))
    (c : EuclideanSpace ℝ (Fin d)),
    Ω = (fun x => T x + c) '' Metric.ball 0 1

/-- Every constant polynomial is harmonic. -/
@[category test, AMS 31 35]
theorem laplacian_C {d : ℕ} (a : ℝ) :
    laplacian (C a : MvPolynomial (Fin d) ℝ) = 0 := by
  simp [laplacian]

/-- Every coordinate polynomial is harmonic. -/
@[category test, AMS 31 35]
theorem laplacian_X {d : ℕ} (i : Fin d) :
    laplacian (X i : MvPolynomial (Fin d) ℝ) = 0 := by
  refine Finset.sum_eq_zero fun j _ => ?_
  by_cases h : j = i
  · subst h
    simp
  · simp [pderiv_X_of_ne (Ne.symm h)]

/-- The Laplacian is additive. -/
@[category test, AMS 31 35]
theorem laplacian_add {d : ℕ} (p q : MvPolynomial (Fin d) ℝ) :
    laplacian (p + q) = laplacian p + laplacian q := by
  simp [laplacian, Finset.sum_add_distrib]

/-- Harmonic polynomials are closed under addition. -/
@[category test, AMS 31 35]
theorem isHarmonicPolynomial_add {d : ℕ} {p q : MvPolynomial (Fin d) ℝ}
    (hp : IsHarmonicPolynomial p) (hq : IsHarmonicPolynomial q) :
    IsHarmonicPolynomial (p + q) := by
  change laplacian (p + q) = 0
  rw [laplacian_add, hp, hq, add_zero]

/-- The open unit ball is an open ellipsoid. -/
@[category test, AMS 31 35]
theorem unitBall_isOpenEllipsoid (d : ℕ) :
    IsOpenEllipsoid (Metric.ball (0 : EuclideanSpace ℝ (Fin d)) 1) := by
  refine ⟨ContinuousLinearEquiv.refl ℝ _, 0, ?_⟩
  ext x
  simp

/-- On the unit sphere, $\sum_i x_i^2$ agrees with the constant polynomial $1$. -/
@[category test, AMS 31 35]
theorem quadratic_sum_agrees_with_one_on_sphere {d : ℕ}
    (x : EuclideanSpace ℝ (Fin d)) (hx : ‖x‖ = 1) :
    evalPoint x (∑ i : Fin d, X i ^ 2) = evalPoint x (1 : MvPolynomial (Fin d) ℝ) := by
  have hsum : evalPoint x (∑ i : Fin d, X i ^ 2) = ∑ i : Fin d, (x i) ^ 2 := by
    simp [evalPoint, eval_pow, eval_X]
  have hone : evalPoint x (1 : MvPolynomial (Fin d) ℝ) = 1 := by
    simp [evalPoint]
  rw [hsum, hone, ← EuclideanSpace.real_norm_sq_eq, hx]
  norm_num

/--
The higher-dimensional Khavinson--Shapiro conjecture. For every $d \ge 3$, every nonempty bounded
open connected set $\Omega \subset \mathbb{R}^d$ with the polynomial Dirichlet property is an open
ellipsoid.
-/
@[category research open, AMS 31 35]
theorem khavinson_shapiro_conjecture :
    ∀ d : ℕ, 3 ≤ d →
      ∀ Ω : Set (EuclideanSpace ℝ (Fin d)),
        IsOpen Ω → IsConnected Ω → Bornology.IsBounded Ω → Ω.Nonempty →
          HasPolynomialDirichletProperty Ω → IsOpenEllipsoid Ω := by
  sorry

end KhavinsonShapiroConjecture
