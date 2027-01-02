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
# The Fontaine--Mazur conjecture

Let $K$ be a number field and let $\rho : G_K \to \mathrm{GL}_n(E)$ be a continuous representation
on a finite extension $E$ of $\mathbb{Q}_p$. The representation is geometric when it is unramified
outside a finite set of places and de Rham at every place above $p$. It comes from geometry when
it is isomorphic to a subquotient of $H^i_{\mathrm{\acute{e}t}}(X_{\overline{K}}, E)(r)$ for a smooth
projective variety $X$ over $K$.

The Fontaine--Mazur conjecture asserts that every irreducible geometric representation comes from
geometry. The converse is a theorem: étale cohomology of a smooth projective variety is unramified
outside finitely many places and de Rham at $p$.

The conjecture is known in dimension $1$. In dimension $2$ over $\mathbb{Q}$, many regular cases
are known by modularity lifting. The general conjecture remains open in dimension at least $3$,
over general number fields, and in irregular cases.

*References:*
- [FM95] J.-M. Fontaine and B. Mazur, *Geometric Galois representations*, Elliptic curves, modular
  forms, and Fermat's last theorem, International Press, 1995, 41–78.
- [Kis09] M. Kisin, *The Fontaine--Mazur conjecture for $\mathrm{GL}_2$*, J. Amer. Math. Soc.
  **22** (2009), 641–690.
- [Eme11] M. Emerton, *Local-global compatibility in the $p$-adic Langlands programme for
  $\mathrm{GL}_2/\mathbb{Q}$*, preprint, 2011.
- [Pan22] L. Pan, *The Fontaine--Mazur conjecture in the residually reducible case*, J. Amer.
  Math. Soc. **35** (2022), 1031–1169.
- [Tho26] J. A. Thorne, *Towards the Fontaine--Mazur conjecture for $\mathrm{GL}_2$*, 2026.
  arXiv:2608.07186.
- [Zha26] X. Zhang, *Modular points and dimensions of Eisenstein deformation spaces*, 2026.
  arXiv:2512.21249.
-/

@[expose] public section

namespace FontaineMazurConjecture

/-- `V` is a subquotient of `W` when it is the image of an equivariant surjection from a
subrepresentation of `W`. Equivalently, `V` is isomorphic to a quotient of one invariant subspace
by another. -/
def IsSubquotient {G E V W : Type*} [Group G] [Field E]
    [AddCommGroup V] [Module E V] [AddCommGroup W] [Module E W]
    (ρV : Representation E G V) (ρW : Representation E G W) : Prop :=
  ∃ (N : Subrepresentation ρW) (f : N.toSubmodule →ₗ[E] V),
    Function.Surjective f ∧
      ∀ (g : G) (x : N.toSubmodule), f (N.toRepresentation g x) = ρV g (f x)

/-- Galois-representation data for the Fontaine--Mazur conjecture. -/
structure GaloisRepData where
  /-- The base number field. -/
  K : Type
  [fieldK : Field K]
  [numberField : NumberField K]
  /-- The residue characteristic. -/
  p : ℕ
  p_prime : p.Prime
  /-- The coefficient field, a finite extension of $\mathbb{Q}_p$. -/
  E : Type
  [fieldE : Field E]
  /-- The absolute Galois group. -/
  G : Type
  [groupG : Group G]
  /-- The underlying vector space of the representation. -/
  V : Type
  [addV : AddCommGroup V]
  [modV : Module E V]
  /-- The continuous Galois representation. -/
  ρ : Representation E G V
  /-- The representation is unramified outside a finite set of places. -/
  IsUnramifiedOutsideFiniteSet : Prop
  /-- The representation is de Rham at every place above `p`. -/
  IsDeRhamAtP : Prop
  /-- The representation is irreducible. -/
  IsIrreducible : Prop
  /-- Smooth projective varieties over `K`. -/
  Variety : Type
  /-- The underlying space of $H^i_{\mathrm{\acute{e}t}}(X_{\overline{K}}, E)(r)$. -/
  cohomology : Variety → ℕ → ℤ → Type
  [addH : ∀ X i r, AddCommGroup (cohomology X i r)]
  [modH : ∀ X i r, Module E (cohomology X i r)]
  /-- The Galois action on étale cohomology. -/
  cohomologyRep : ∀ X i r, Representation E G (cohomology X i r)
  /-- The variety $\operatorname{Spec} K$. -/
  specK : Variety
  /-- $H^0_{\mathrm{\acute{e}t}}(\operatorname{Spec} K_{\overline{K}}, E)$ is the trivial line. -/
  specH0 : cohomology specK 0 0 ≃ₗ[E] E
  specH0_equivariant : ∀ (g : G) (x : cohomology specK 0 0),
    specH0 (cohomologyRep specK 0 0 g x) = specH0 x
  /-- Tate twist of the given representation. -/
  twist : ℤ → Representation E G V
  twist_zero : twist 0 = ρ
  /-- Twisting cohomology by `s` adds `s` to the Tate twist. -/
  cohomologyTwist : ∀ (X : Variety) (i : ℕ) (r s : ℤ),
    cohomology X i r ≃ₗ[E] cohomology X i (r + s)
  cohomologyTwist_equivariant : ∀ (X : Variety) (i : ℕ) (r s : ℤ) (g : G)
      (x : cohomology X i r),
    cohomologyTwist X i r s (cohomologyRep X i r g x) =
      cohomologyRep X i (r + s) g (cohomologyTwist X i r s x)

attribute [instance] GaloisRepData.fieldK GaloisRepData.numberField GaloisRepData.fieldE
  GaloisRepData.groupG GaloisRepData.addV GaloisRepData.modV GaloisRepData.addH GaloisRepData.modH

/-- The representation comes from geometry when it is a subquotient of a Tate twist of the étale
cohomology of a smooth projective variety. -/
def ComesFromGeometry (D : GaloisRepData) : Prop :=
  ∃ (X : D.Variety) (i : ℕ) (r : ℤ), IsSubquotient D.ρ (D.cohomologyRep X i r)

/-- A representation is a subquotient of itself. -/
@[category test, AMS 11 14]
theorem isSubquotient_refl {G E V : Type*} [Group G] [Field E]
    [AddCommGroup V] [Module E V] (ρ : Representation E G V) :
    IsSubquotient ρ ρ := by
  refine ⟨⊤, (⊤ : Subrepresentation ρ).toSubmodule.subtype, ?_, ?_⟩
  · intro v
    exact ⟨⟨v, Submodule.mem_top⟩, rfl⟩
  · intro g x
    rfl

/-- An invariant subrepresentation is a subquotient of the ambient representation. -/
@[category test, AMS 11 14]
theorem isSubquotient_of_subrep {G E W : Type*} [Group G] [Field E]
    [AddCommGroup W] [Module E W] (ρ : Representation E G W) (N : Subrepresentation ρ) :
    IsSubquotient N.toRepresentation ρ := by
  refine ⟨N, LinearMap.id, Function.surjective_id, ?_⟩
  intro g x
  rfl

/-- Being a subquotient is preserved by an isomorphism of the source representation. -/
@[category test, AMS 11 14]
theorem isSubquotient_of_iso {G E V V' W : Type*} [Group G] [Field E]
    [AddCommGroup V] [Module E V] [AddCommGroup V'] [Module E V']
    [AddCommGroup W] [Module E W]
    (ρV : Representation E G V) (ρV' : Representation E G V') (ρW : Representation E G W)
    (e : V ≃ₗ[E] V') (he : ∀ g v, e (ρV g v) = ρV' g (e v))
    (h : IsSubquotient ρV ρW) :
    IsSubquotient ρV' ρW := by
  obtain ⟨N, f, hf, hfeq⟩ := h
  refine ⟨N, e.toLinearMap.comp f, e.surjective.comp hf, ?_⟩
  intro g x
  simp [hfeq, he]

/-- The trivial representation comes from $H^0_{\mathrm{\acute{e}t}}(\operatorname{Spec} K)$. -/
@[category test, AMS 11 14]
theorem trivial_rep_comesFromGeometry (D : GaloisRepData)
    (hV : D.V ≃ₗ[D.E] D.E)
    (hρ : ∀ (g : D.G) (v : D.V), hV (D.ρ g v) = hV v) :
    ComesFromGeometry D := by
  let N : Subrepresentation (D.cohomologyRep D.specK 0 0) := ⊤
  let f : N.toSubmodule →ₗ[D.E] D.V :=
    hV.symm.toLinearMap.comp (D.specH0.toLinearMap.comp N.toSubmodule.subtype)
  refine ⟨D.specK, 0, 0, N, f, ?_, ?_⟩
  · intro v
    refine ⟨⟨D.specH0.symm (hV v), Submodule.mem_top⟩, ?_⟩
    simp [f]
  · intro g x
    have hx : D.specH0 (N.toRepresentation g x).1 = D.specH0 x.1 :=
      D.specH0_equivariant g x.1
    apply hV.injective
    calc
      hV (f (N.toRepresentation g x)) = D.specH0 (N.toRepresentation g x).1 := by simp [f]
      _ = D.specH0 x.1 := hx
      _ = hV (f x) := by simp [f]
      _ = hV (D.ρ g (f x)) := (hρ g (f x)).symm

/-- A Tate twist of a representation coming from geometry again comes from geometry. -/
@[category test, AMS 11 14]
theorem tate_twist_preserves_comesFromGeometry (D : GaloisRepData) (s : ℤ)
    (htwist : ∀ (g : D.G) (v : D.V), D.twist s g v = D.ρ g v)
    (h : ComesFromGeometry D) :
    ∃ (X : D.Variety) (i : ℕ) (r : ℤ), IsSubquotient (D.twist s) (D.cohomologyRep X i r) := by
  obtain ⟨X, i, r, N, f, hf, hfeq⟩ := h
  refine ⟨X, i, r + s, ?_⟩
  let e := D.cohomologyTwist X i r s
  let N' : Subrepresentation (D.cohomologyRep X i (r + s)) :=
    { toSubmodule := N.toSubmodule.map e.toLinearMap
      apply_mem_toSubmodule := by
        intro g x hx
        obtain ⟨y, hy, rfl⟩ := hx
        refine ⟨D.cohomologyRep X i r g y, N.apply_mem_toSubmodule g hy, ?_⟩
        simpa [e] using D.cohomologyTwist_equivariant X i r s g y }
  have hmem (x : N'.toSubmodule) : e.symm x.1 ∈ N.toSubmodule := by
    obtain ⟨y, hy, hyx⟩ := x.2
    have hy' : y ∈ N.toSubmodule := hy
    have hxy : e.symm x.1 = y := by
      rw [← hyx]
      simp [e]
    rwa [hxy]
  let φ : N'.toSubmodule →ₗ[D.E] N.toSubmodule :=
    { toFun := fun x => ⟨e.symm x.1, hmem x⟩
      map_add' := by
        intro a b
        ext
        simp
      map_smul' := by
        intro a b
        ext
        simp }
  refine ⟨N', f.comp φ, ?_, ?_⟩
  · intro v
    obtain ⟨x, hx⟩ := hf v
    refine ⟨⟨e x.1, ⟨x.1, x.2, rfl⟩⟩, ?_⟩
    have : φ ⟨e x.1, ⟨x.1, x.2, rfl⟩⟩ = x := by
      ext
      simp [φ, e]
    simp [this, hx]
  · intro g x
    have hcomm : φ (N'.toRepresentation g x) = N.toRepresentation g (φ x) := by
      ext
      apply e.injective
      have heq := D.cohomologyTwist_equivariant X i r s g (e.symm x.1)
      -- `e (g • e.symm x) = g • x`
      simpa [φ, e, N', Subrepresentation.toRepresentation] using heq.symm
    change f (φ (N'.toRepresentation g x)) = D.twist s g (f (φ x))
    rw [hcomm, hfeq, htwist]

/--
The Fontaine--Mazur conjecture. Every continuous irreducible geometric $p$-adic representation of
the absolute Galois group of a number field comes from geometry.
-/
@[category research open, AMS 11 14]
theorem fontaine_mazur_conjecture (D : GaloisRepData)
    (_hunr : D.IsUnramifiedOutsideFiniteSet) (_hDR : D.IsDeRhamAtP) (_hirr : D.IsIrreducible) :
    ComesFromGeometry D := by
  sorry

end FontaineMazurConjecture
