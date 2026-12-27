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
# Is a $G$-bundle over $\mathbb{R}$ with all slabs isomorphic a trivial $G$-bundle?

*Reference:* [mathoverflow/352937](https://mathoverflow.net/questions/352937)
asked by user [*Bedovlat*](https://mathoverflow.net/users/89313/bedovlat)

Let $G$ be a Lie group acting smoothly on a connected manifold $M$, and let $f : M \to \mathbb{R}$
be smooth and $G$-invariant. Suppose that for any two open intervals $I, J \subseteq \mathbb{R}$
the $G$-bundles $f^{-1}(I)$ and $f^{-1}(J)$ are isomorphic. Is $f$ then isomorphic to the trivial
$G$-bundle $\mathbb{R} \times f^{-1}(0) \to \mathbb{R}$? The asker notes that a locally trivial
bundle over $\mathbb{R}$ is trivial, so the issue is local triviality; the action need not be
proper.

Conventions:
* Manifolds are finite-dimensional, Hausdorff, second countable, smooth and without boundary.
* An open interval is an open, nonempty, order-connected subset of $\mathbb{R}$ (half-lines and
  $\mathbb{R}$ included).
* An isomorphism of the $G$-bundles over $I$ and $J$ is a $G$-equivariant diffeomorphism
  $\Phi : f^{-1}(I) \to f^{-1}(J)$ (with inverse $\Psi$) over a diffeomorphism
  $\varphi : I \to J$ (with smooth inverse $\psi : J \to I$) of the bases, i.e.
  $f \circ \Phi = \varphi \circ f$. Maps are given on all of $M$ and only their restrictions
  matter.
* Since $f^{-1}(0)$ is not a priori a manifold, triviality is stated as the existence of a smooth
  $G$-equivariant $\mathbb{R}$-flow $\mathrm{Fl}$ on $M$ with $f(\mathrm{Fl}(t, x)) = f(x) + t$.
  This is equivalent: $x \mapsto (f(x), \mathrm{Fl}(-f(x), x))$ is then a $G$-equivariant
  diffeomorphism $M \cong \mathbb{R} \times f^{-1}(0)$ over $\mathbb{R}$, and conversely a
  trivialization gives such a flow.
-/

@[expose] public section

namespace Mathoverflow352937

open Set
open scoped Manifold ContDiff

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  {M : Type*} [TopologicalSpace M] [ChartedSpace E M]
  {G : Type*} [Group G] [MulAction G M]

/-- An open interval of `ℝ`: an open, nonempty, order-connected subset. -/
def IsOpenInterval (I : Set ℝ) : Prop :=
  IsOpen I ∧ I.Nonempty ∧ I.OrdConnected

/-- The `G`-bundles `f⁻¹(I) → I` and `f⁻¹(J) → J` are isomorphic: a `G`-equivariant
diffeomorphism `Φ : f⁻¹(I) → f⁻¹(J)` (with inverse `Ψ`) covering a diffeomorphism `φ : I → J`
(with inverse `ψ`) of the base intervals. -/
def SlabIso (f : M → ℝ) (I J : Set ℝ) : Prop :=
  ∃ (Φ Ψ : M → M) (φ ψ : ℝ → ℝ),
    MapsTo Φ (f ⁻¹' I) (f ⁻¹' J) ∧ MapsTo Ψ (f ⁻¹' J) (f ⁻¹' I) ∧
    (∀ x ∈ f ⁻¹' I, Ψ (Φ x) = x) ∧ (∀ y ∈ f ⁻¹' J, Φ (Ψ y) = y) ∧
    ContMDiffOn 𝓘(ℝ, E) 𝓘(ℝ, E) ∞ Φ (f ⁻¹' I) ∧
    ContMDiffOn 𝓘(ℝ, E) 𝓘(ℝ, E) ∞ Ψ (f ⁻¹' J) ∧
    (∀ g : G, ∀ x ∈ f ⁻¹' I, Φ (g • x) = g • Φ x) ∧
    MapsTo φ I J ∧ MapsTo ψ J I ∧ (∀ t ∈ I, ψ (φ t) = t) ∧ (∀ t ∈ J, φ (ψ t) = t) ∧
    ContDiffOn ℝ ∞ φ I ∧ ContDiffOn ℝ ∞ ψ J ∧
    (∀ x ∈ f ⁻¹' I, f (Φ x) = φ (f x))

/-- `ℝ` is an open interval. -/
@[category test, AMS 57]
theorem isOpenInterval_univ : IsOpenInterval univ :=
  ⟨isOpen_univ, univ_nonempty, ordConnected_univ⟩

/-- Every slab is isomorphic to itself, via the identity. -/
@[category test, AMS 57]
theorem slabIso_refl (f : M → ℝ) (I : Set ℝ) : SlabIso (E := E) (G := G) f I I :=
  ⟨id, id, id, id, mapsTo_id _, mapsTo_id _, fun _ _ => rfl, fun _ _ => rfl,
    contMDiff_id.contMDiffOn, contMDiff_id.contMDiffOn, fun _ _ _ => rfl, mapsTo_id _,
    mapsTo_id _, fun _ _ => rfl, fun _ _ => rfl, contDiff_id.contDiffOn, contDiff_id.contDiffOn,
    fun _ _ => rfl⟩

/--
Let $G$ be a Lie group acting smoothly on a connected manifold $M$ and $f : M \to \mathbb{R}$ a
smooth $G$-invariant function such that $f^{-1}(I)$ and $f^{-1}(J)$ are isomorphic $G$-bundles for
any two open intervals $I, J$. Is $f : M \to \mathbb{R}$ a trivial $G$-bundle, i.e. is there a
smooth $G$-equivariant flow $\mathrm{Fl}$ on $M$ with $f(\mathrm{Fl}(t, x)) = f(x) + t$?
-/
@[category research open, question, AMS 57 58]
theorem exists_equivariant_flow :
    ∀ (E : Type) [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
      (M : Type) [TopologicalSpace M] [ChartedSpace E M] [IsManifold 𝓘(ℝ, E) ∞ M] [T2Space M]
      [SecondCountableTopology M] [ConnectedSpace M]
      (EG : Type) [NormedAddCommGroup EG] [NormedSpace ℝ EG] [FiniteDimensional ℝ EG]
      (G : Type) [Group G] [TopologicalSpace G] [ChartedSpace EG G]
      [LieGroup 𝓘(ℝ, EG) ∞ G] [T2Space G] [SecondCountableTopology G] [MulAction G M],
      ContMDiff (𝓘(ℝ, EG).prod 𝓘(ℝ, E)) 𝓘(ℝ, E) ∞ (fun p : G × M => p.1 • p.2) →
      ∀ f : M → ℝ, ContMDiff 𝓘(ℝ, E) 𝓘(ℝ, ℝ) ∞ f →
      (∀ (g : G) (x : M), f (g • x) = f x) →
      (∀ I J : Set ℝ, IsOpenInterval I → IsOpenInterval J → SlabIso (E := E) (G := G) f I J) →
      ∃ Fl : ℝ × M → M,
        ContMDiff (𝓘(ℝ, ℝ).prod 𝓘(ℝ, E)) 𝓘(ℝ, E) ∞ Fl ∧
        (∀ x, Fl (0, x) = x) ∧
        (∀ (s t : ℝ) (x : M), Fl (s, Fl (t, x)) = Fl (s + t, x)) ∧
        (∀ (t : ℝ) (x : M), f (Fl (t, x)) = f x + t) ∧
        (∀ (g : G) (t : ℝ) (x : M), Fl (t, g • x) = g • Fl (t, x)) := by
  sorry

end Mathoverflow352937
