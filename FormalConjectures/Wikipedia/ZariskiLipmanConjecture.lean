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
# The Zariski–Lipman conjecture

Let $k$ be a field of characteristic zero (for example $k = \mathbb{C}$) and let $R$ be a finitely
generated commutative integral domain over $k$, representing the coordinate ring of an irreducible
affine algebraic variety $V = \operatorname{Spec} R$ over $k$. The $R$-module of $k$-linear
derivations $\operatorname{Der}_k(R, R)$ corresponds to the tangent sheaf $\mathcal{T}_V$ of $V$.

When $V$ is smooth (equivalently, $R$ is a regular ring), $\operatorname{Der}_k(R, R)$ is a
finitely generated projective $R$-module (the tangent sheaf $\mathcal{T}_V$ is locally free).
The **Zariski–Lipman conjecture** (proposed by Zariski and investigated by Lipman [Li65]) asserts
the converse: if $\operatorname{Der}_k(R, R)$ is a projective $R$-module (or locally, if
$\operatorname{Der}_k(R_{\mathfrak{p}}, R_{\mathfrak{p}})$ is a free $R_{\mathfrak{p}}$-module at a
prime ideal $\mathfrak{p}$), then $R$ is regular (respectively, $R_{\mathfrak{p}}$ is a regular
local ring).

Both the characteristic-zero hypothesis and reducedness are essential: Lipman [Li65] constructed
counterexamples in positive characteristic (such as $k[x, y, z] / (z^p + xy)$ in characteristic
$p > 0$), and non-reduced zero-dimensional algebras can have trivial (hence free) derivation module.
In characteristic zero, Lipman [Li65, Proposition 2.1] proved that freeness of the derivation module
implies normality (`IsIntegrallyClosed R`), which immediately settles the one-dimensional (curve)
case. Subsequent work proved the conjecture for hypersurfaces [SS72], positively graded algebras
[Ho77], and varieties whose singular locus has codimension at least $3$ [Fl88], but the general
conjecture remains open.

*References:*
- [Wikipedia: Zariski–Lipman conjecture](https://en.wikipedia.org/wiki/Zariski%E2%80%93Lipman_conjecture)
- [Li65] J. Lipman, *Free derivation modules on algebraic varieties*, Amer. J. Math. **87** (1965),
  874–898.
- [SS72] G. Scheja and U. Storch, *Differentielle Eigenschaften der Lokalisierungen analytischer
  Algebren*, Math. Ann. **197** (1972), 137–170.
- [Ho77] M. Hochster, *The Zariski–Lipman conjecture in the graded case*, J. Algebra **47**
  (1977), 411–424.
- [Fl88] H. Flenner, *Extendability of differential forms on non-isolated singularities*, Invent.
  Math. **94** (1988), 317–326.
-/

@[expose] public section

open scoped Polynomial

namespace ZariskiLipmanConjecture

/-- For any commutative ring $R$, the $R[X]$-module $\operatorname{Der}_R(R[X], R[X])$ is
$R[X]$-linearly isomorphic to $R[X]$ via $D \mapsto D(X)$ and $p \mapsto p \cdot \frac{d}{dX}$. -/
noncomputable def polynomialDerivationEquiv (R : Type*) [CommRing R] :
    Derivation R R[X] R[X] ≃ₗ[R[X]] R[X] where
  toFun D := D Polynomial.X
  map_add' _ _ := rfl
  map_smul' _ _ := rfl
  invFun p := p • Polynomial.derivative'
  left_inv D := Polynomial.derivation_ext <| by
    simp [Polynomial.derivative']
  right_inv p := by
    simp [Polynomial.derivative']

/-- On the affine line $\mathbb{A}^1_k$ (coordinate ring $k[X]$ over a field $k$), the derivation
module $\operatorname{Der}_k(k[X], k[X])$ is free of rank $1$, hence projective, and $k[X]$ is a
regular ring. -/
@[category test, AMS 13 14]
theorem polynomial_derivation_free_and_regular (k : Type*) [Field k] :
    Module.Free k[X] (Derivation k k[X] k[X]) ∧
      Module.Projective k[X] (Derivation k k[X] k[X]) ∧
      IsRegularRing k[X] := by
  have hfree : Module.Free k[X] (Derivation k k[X] k[X]) :=
    Module.Free.of_equiv (polynomialDerivationEquiv k).symm
  exact ⟨hfree, inferInstance, inferInstance⟩

/-- On a point $\operatorname{Spec} k$ (coordinate ring $k$), every $k$-derivation of $k$
vanishes, so $\operatorname{Der}_k(k, k)$ is projective (free of rank $0$) and $k$ is regular. -/
@[category test, AMS 13 14]
theorem field_derivation_projective_and_regular (k : Type*) [Field k] :
    Subsingleton (Derivation k k k) ∧
      Module.Projective k (Derivation k k k) ∧
      IsRegularRing k := by
  have hsub : Subsingleton (Derivation k k k) := by
    refine ⟨fun D₁ D₂ => ?_⟩
    ext x
    simpa [Algebra.algebraMap_self] using (D₁.map_algebraMap x).trans (D₂.map_algebraMap x).symm
  exact ⟨hsub, inferInstance, inferInstance⟩

/-- **Converse direction (smoothness implies locally free tangent sheaf)**: if $k$ is a field of
characteristic zero and $R$ is a regular finitely generated commutative $k$-algebra, then the
derivation module $\operatorname{Der}_k(R, R)$ is a projective $R$-module. -/
@[category textbook, AMS 13 14]
theorem projective_derivation_of_isRegularRing
    (k R : Type*) [Field k] [CharZero k] [CommRing R] [Algebra k R] [Algebra.FiniteType k R]
    [IsRegularRing R] :
    Module.Projective R (Derivation k R R) := by
  sorry

/-- **Lipman's normality theorem** [Li65, Proposition 2.1]: if $k$ is a field of characteristic zero
and $R$ is a finitely generated commutative $k$-domain whose derivation module
$\operatorname{Der}_k(R, R)$ is projective over $R$, then $R$ is integrally closed (normal). -/
@[category research solved, AMS 13 14]
theorem lipman_normal_of_projective_derivation
    (k R : Type*) [Field k] [CharZero k] [CommRing R] [IsDomain R]
    [Algebra k R] [Algebra.FiniteType k R]
    [Module.Projective R (Derivation k R R)] :
    IsIntegrallyClosed R := by
  sorry

/-- **Curve case of the Zariski–Lipman conjecture** [Li65]: for a one-dimensional finitely
generated commutative $k$-domain $R$ over a field $k$ of characteristic zero, if
$\operatorname{Der}_k(R, R)$ is projective over $R$, then $R$ is regular. This follows from
`lipman_normal_of_projective_derivation` since a one-dimensional integrally closed Noetherian
domain is a Dedekind domain, hence regular. -/
@[category research solved, AMS 13 14]
theorem zariski_lipman_conjecture_dim_one
    (k R : Type*) [Field k] [CharZero k] [CommRing R] [IsDomain R]
    [Algebra k R] [Algebra.FiniteType k R]
    (hdim : ringKrullDim R = 1)
    [Module.Projective R (Derivation k R R)] :
    IsRegularRing R := by
  sorry

/-- **The Zariski–Lipman conjecture** (global affine form) [Li65]: let $k$ be a field of
characteristic zero and let $R$ be a finitely generated commutative integral domain over $k$.
If the $R$-module of $k$-derivations $\operatorname{Der}_k(R, R)$ is projective (equivalently,
the tangent sheaf of $\operatorname{Spec} R$ is locally free), then $R$ is a regular ring
(equivalently, $\operatorname{Spec} R$ is smooth over $k$). -/
@[category research open, AMS 13 14]
theorem zariski_lipman_conjecture
    (k R : Type*) [Field k] [CharZero k] [CommRing R] [IsDomain R]
    [Algebra k R] [Algebra.FiniteType k R]
    [Module.Projective R (Derivation k R R)] :
    IsRegularRing R := by
  sorry

/-- **The Zariski–Lipman conjecture** (local form) [Li65]: let $k$ be a field of characteristic
zero, let $R$ be a finitely generated commutative integral domain over $k$, and let
$\mathfrak{p} \subset R$ be a prime ideal. If the derivation module
$\operatorname{Der}_k(R_{\mathfrak{p}}, R_{\mathfrak{p}})$ is a free $R_{\mathfrak{p}}$-module,
then $R_{\mathfrak{p}}$ is a regular local ring. -/
@[category research open, AMS 13 14]
theorem zariski_lipman_conjecture_local
    (k R : Type*) [Field k] [CharZero k] [CommRing R] [IsDomain R]
    [Algebra k R] [Algebra.FiniteType k R]
    (p : Ideal R) [p.IsPrime]
    [Module.Free (Localization.AtPrime p)
      (Derivation k (Localization.AtPrime p) (Localization.AtPrime p))] :
    IsRegularLocalRing (Localization.AtPrime p) := by
  sorry

end ZariskiLipmanConjecture
