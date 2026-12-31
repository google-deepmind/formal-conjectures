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
# The hot spots conjecture

Let $\Omega \subset \mathbb{R}^d$ be a bounded domain and let $u \not\equiv 0$ be an eigenfunction
for the first nonzero eigenvalue $\mu_2(\Omega)$ of the Laplacian on $\Omega$ with Neumann boundary
conditions. Bañuelos and Burdzy [BB99, §1] state the hot spots conjecture in two forms:
* (HS1) $\inf_{\partial \Omega} u < u(y) < \sup_{\partial \Omega} u$ for every $y \in \Omega$;
* (HS2) $\inf_{\partial \Omega} u \le u(y) \le \sup_{\partial \Omega} u$ for every $y \in \Omega$.

The conjecture is due to J. Rauch, who proposed it in a 1974 lecture [BB99, §1] (see also
[Ra75]). Bañuelos and Burdzy attribute to Rauch the strict form (HS1) for every domain, and to
Kawohl [Ka85, p. 56] its restriction to convex domains.
This file states the convex planar forms of (HS2) and (HS1): the maximum and minimum of $u$ over
$\overline{\Omega}$ are attained on $\partial \Omega$, respectively only on $\partial \Omega$.

Mathlib has no Sobolev spaces, so we use the variational characterisation:
$$\mu_2(\Omega) = \inf \left\{ \frac{\int_\Omega |\nabla f|^2}{\int_\Omega f^2} :
  f \in C^\infty(\mathbb{R}^d),\ \int_\Omega f = 0,\ f \not\equiv 0 \text{ on } \Omega \right\}.$$
Restrictions of smooth functions on $\mathbb{R}^d$ are dense in $H^1(\Omega)$ when $\Omega$ is a
bounded Lipschitz domain, for example a bounded convex open set. For such $\Omega$ this infimum is
the first nonzero Neumann eigenvalue, and the weak equation in `IsSecondNeumannEigenfunction` with
smooth test functions on $\mathbb{R}^d$ is the weak Neumann eigenvalue equation in $H^1(\Omega)$.

## Existing results
- The conjecture fails for some planar domains with holes [BW99].
- It fails for some bounded convex domains in high dimension [dDP24].
- It holds for triangles [JM20, JM22], for convex planar domains with two axes of symmetry [JN00],
  and for lip domains [AB04].
- A recent preprint [Li26, Theorem 1.1] claims that on every bounded simply connected planar
  Hölder domain, a class that contains the bounded convex planar domains, no eigenfunction for
  $\mu_2(\Omega)$ has an interior critical point, even when $\mu_2(\Omega)$ is multiple. This would
  imply both planar statements in this file.

## References
* [Ra75] J. Rauch, *Five problems: an introduction to the qualitative theory of partial
  differential equations*, in Partial Differential Equations and Related Topics,
  Lecture Notes in Math. 446, Springer (1975).
* [Ka85] B. Kawohl, *Rearrangements and Convexity of Level Sets in PDE*,
  Lecture Notes in Math. 1150, Springer (1985).
* [BB99] R. Bañuelos and K. Burdzy, *On the "hot spots" conjecture of J. Rauch*,
  J. Funct. Anal. 164 (1999).
* [BW99] K. Burdzy and W. Werner, *A counterexample to the "hot spots" conjecture*,
  Ann. of Math. 149 (1999).
* [JN00] D. Jerison and N. Nadirashvili, *The "hot spots" conjecture for domains with two axes of
  symmetry*, J. Amer. Math. Soc. 13 (2000).
* [AB04] R. Atar and K. Burdzy, *On Neumann eigenfunctions in lip domains*,
  J. Amer. Math. Soc. 17 (2004).
* [JM20] C. Judge and S. Mondal, *Euclidean triangles have no hot spots*,
  Ann. of Math. 191 (2020).
* [JM22] C. Judge and S. Mondal, *Erratum: Euclidean triangles have no hot spots*,
  Ann. of Math. 195 (2022).
* [dDP24] J. de Dios Pont, *Convex sets can have interior hot spots*,
  [arXiv:2412.06344](https://arxiv.org/abs/2412.06344) (2024).
* [Li26] Y. Li, *Strict hot spots and absence of interior critical points on simply connected
  planar Hölder domains*, [arXiv:2611.29324](https://arxiv.org/abs/2611.29324) (2026).
-/

@[expose] public section

open MeasureTheory Set
open scoped ContDiff EuclideanGeometry RealInnerProductSpace

namespace HotSpots

variable {d : ℕ}

/--
The first nonzero Neumann eigenvalue $\mu_2(\Omega)$ of a bounded open set
$\Omega \subseteq \mathbb{R}^d$, defined as the infimum of the Rayleigh quotient
$\int_\Omega |\nabla f|^2 / \int_\Omega f^2$ over smooth functions $f$ on $\mathbb{R}^d$ with
$\int_\Omega f = 0$ that are not almost everywhere zero on $\Omega$.

For a bounded Lipschitz domain, such as a bounded convex open set, this agrees with the usual
$H^1$ definition.
-/
noncomputable def secondNeumannEigenvalue (Ω : Set (ℝ^d)) : ℝ :=
  sInf {q | ∃ f : ℝ^d → ℝ, ContDiff ℝ ∞ f ∧ ∫ x in Ω, f x = 0 ∧
    ¬ (f =ᵐ[volume.restrict Ω] 0) ∧
    q = (∫ x in Ω, ‖gradient f x‖ ^ 2) / ∫ x in Ω, f x ^ 2}

/--
The function $u$ is an eigenfunction for the first nonzero Neumann eigenvalue $\mu_2(\Omega)$
of $\Omega$: it is smooth in $\Omega$, continuous on $\overline{\Omega}$, has square-integrable
gradient on $\Omega$, is not identically zero on $\Omega$, and satisfies the weak Neumann equation
$\int_\Omega \langle \nabla u, \nabla \varphi \rangle = \mu_2(\Omega) \int_\Omega u \varphi$
for every smooth $\varphi$ on $\mathbb{R}^d$.

Smoothness is only required in the interior: on a polygon the eigenfunctions are in general not
smooth up to the boundary.
-/
structure IsSecondNeumannEigenfunction (Ω : Set (ℝ^d)) (u : ℝ^d → ℝ) : Prop where
  smoothOn : ContDiffOn ℝ ∞ u Ω
  continuousOn_closure : ContinuousOn u (closure Ω)
  integrableOn_gradient_sq : IntegrableOn (fun x ↦ ‖gradient u x‖ ^ 2) Ω
  ne_zero : ∃ x ∈ Ω, u x ≠ 0
  weak_eq : ∀ φ : ℝ^d → ℝ, ContDiff ℝ ∞ φ →
    ∫ x in Ω, ⟪gradient u x, gradient φ x⟫ = secondNeumannEigenvalue Ω * ∫ x in Ω, u x * φ x

/-- The function $u$ attains its maximum and its minimum over $\overline{\Omega}$ at points of
$\partial \Omega$. -/
def HasBoundaryExtrema (Ω : Set (ℝ^d)) (u : ℝ^d → ℝ) : Prop :=
  (∃ x ∈ frontier Ω, IsMaxOn u (closure Ω) x) ∧ ∃ x ∈ frontier Ω, IsMinOn u (closure Ω) x

/-- The function $u$ attains its maximum and its minimum over $\overline{\Omega}$ at points of
$\partial \Omega$, and at no point of $\Omega$. -/
def HasOnlyBoundaryExtrema (Ω : Set (ℝ^d)) (u : ℝ^d → ℝ) : Prop :=
  HasBoundaryExtrema Ω u ∧ ∀ x ∈ Ω, ¬ IsMaxOn u (closure Ω) x ∧ ¬ IsMinOn u (closure Ω) x

/-- The hot spots conjecture in $\mathbb{R}^d$: for every nonempty bounded convex open set
$\Omega \subseteq \mathbb{R}^d$, every eigenfunction for $\mu_2(\Omega)$ attains its maximum and
minimum over $\overline{\Omega}$ on $\partial \Omega$. -/
def HotSpotsConjectureFor (d : ℕ) : Prop :=
  ∀ Ω : Set (ℝ^d), IsOpen Ω → Bornology.IsBounded Ω → Convex ℝ Ω → Ω.Nonempty →
    ∀ u, IsSecondNeumannEigenfunction Ω u → HasBoundaryExtrema Ω u

/-- The Rayleigh quotient is nonnegative, so $\mu_2(\Omega) \ge 0$. -/
@[category test, AMS 35]
theorem secondNeumannEigenvalue_nonneg (Ω : Set (ℝ^d)) : 0 ≤ secondNeumannEigenvalue Ω := by
  refine Real.sInf_nonneg ?_
  rintro _ ⟨f, -, -, -, rfl⟩
  exact div_nonneg (integral_nonneg fun _ ↦ by positivity)
    (integral_nonneg fun _ ↦ by positivity)

/-- The definitions are not vacuous: a nonempty bounded convex open set in $\mathbb{R}^d$,
$d \ge 1$, has an eigenfunction for $\mu_2(\Omega)$. -/
@[category test, AMS 35]
theorem exists_isSecondNeumannEigenfunction (hd : 1 ≤ d) (Ω : Set (ℝ^d)) (hΩo : IsOpen Ω)
    (hΩb : Bornology.IsBounded Ω) (hΩc : Convex ℝ Ω) (hΩn : Ω.Nonempty) :
    ∃ u, IsSecondNeumannEigenfunction Ω u := by
  sorry

/-- **The hot spots conjecture**, convex planar form of (HS2) in [BB99, §1]: let
$\Omega \subset \mathbb{R}^2$ be a bounded convex domain and $u$ an eigenfunction for the first
nonzero Neumann eigenvalue of $\Omega$. Then $u$ attains its maximum and minimum over
$\overline{\Omega}$ on $\partial \Omega$.

A recent preprint [Li26, Theorem 1.1] claims a proof of this statement and of its strong form. -/
@[category research open, AMS 35]
theorem hot_spots_conjecture (Ω : Set (ℝ^2)) (hΩo : IsOpen Ω) (hΩb : Bornology.IsBounded Ω)
    (hΩc : Convex ℝ Ω) (hΩn : Ω.Nonempty) (u : ℝ^2 → ℝ)
    (hu : IsSecondNeumannEigenfunction Ω u) :
    HasBoundaryExtrema Ω u := by
  sorry

/-- **The hot spots conjecture, strong form**, convex planar form of (HS1) in [BB99, §1], which
Kawohl [Ka85, p. 56] conjectured for convex domains in every dimension: let
$\Omega \subset \mathbb{R}^2$ be a bounded convex domain and $u$ an eigenfunction for the first
nonzero Neumann eigenvalue of $\Omega$. Then $u$ attains its maximum and minimum over
$\overline{\Omega}$ only on $\partial \Omega$. -/
@[category research open, AMS 35]
theorem hot_spots_conjecture.variants.strong (Ω : Set (ℝ^2)) (hΩo : IsOpen Ω)
    (hΩb : Bornology.IsBounded Ω) (hΩc : Convex ℝ Ω) (hΩn : Ω.Nonempty) (u : ℝ^2 → ℝ)
    (hu : IsSecondNeumannEigenfunction Ω u) :
    HasOnlyBoundaryExtrema Ω u := by
  sorry

/-- The strong form of the hot spots conjecture holds for triangles [JM20, JM22]: an eigenfunction
for the first nonzero Neumann eigenvalue of an open triangle attains its maximum and minimum only
on the boundary. The proof in [JM20] has a gap for acute triangles; [JM22, Theorem A] covers
acute triangles and [JM22, Theorem 4.1] right and obtuse ones. -/
@[category research solved, AMS 35]
theorem hot_spots_conjecture.variants.triangle (a b c : ℝ^2)
    (habc : AffineIndependent ℝ ![a, b, c]) (u : ℝ^2 → ℝ)
    (hu : IsSecondNeumannEigenfunction (interior (convexHull ℝ {a, b, c})) u) :
    HasOnlyBoundaryExtrema (interior (convexHull ℝ {a, b, c})) u := by
  sorry

/-- The hot spots conjecture fails for convex domains in high dimension [dDP24]: for all
sufficiently large $d$ there is a bounded convex domain in $\mathbb{R}^d$ with an eigenfunction
for the first nonzero Neumann eigenvalue whose maximum or minimum over $\overline{\Omega}$ is not
attained on $\partial \Omega$. -/
@[category research solved, AMS 35]
theorem hot_spots_conjecture.variants.convex_high_dim :
    ∃ N, ∀ d ≥ N, ¬ HotSpotsConjectureFor d := by
  sorry

end HotSpots
