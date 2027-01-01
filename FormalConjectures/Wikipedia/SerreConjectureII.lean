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
# Serre's conjecture II

Let $k$ be a perfect field of cohomological dimension $\operatorname{cd}(k) \le 2$, and let $G$
be a simply connected semisimple linear algebraic group over $k$. **Serre's conjecture II**
(proposed by Jean-Pierre Serre in 1962) asserts that the first Galois cohomology pointed set
$H^1(k, G)$ is trivial; equivalently, every $G$-torsor over $\operatorname{Spec}(k)$ is trivial.

We model an affine algebraic group $G$ over $k$ by its coordinate commutative Hopf algebra
$A = k[G]$, whose functor of $R$-points is $G(R) = \operatorname{AlgHom}_k(A, R)$ equipped with
the convolution group structure. Smoothness is expressed by `Algebra.Smooth k A`, geometric
connectedness by `IsDomain (AlgebraicClosure k ⊗[k] A)`, semisimplicity by the absence of
nontrivial smooth connected commutative normal closed subgroups over $\bar{k}$, and simple
connectedness by the absence of nontrivial central isogenies $H \to G_{\bar{k}}$ from smooth
connected algebraic groups over $\bar{k}$.

*References:*
- [Wikipedia](https://en.wikipedia.org/wiki/Serre%27s_conjecture_II_(algebra))
- [Se97] J.-P. Serre, *Galois Cohomology*, Springer, 1997, Chapter III, §3.1.
  [Springer](https://link.springer.com/chapter/10.1007/978-1-4419-6211-9_3)
- [Gi10] P. Gille, *Serre's conjecture II: a survey*, in *Quadratic Forms, Linear Algebraic
  Groups, and Cohomology*, Developments in Mathematics 18 (2010), 41–56.
  [PDF](https://www.math.uni-bielefeld.de/lag/man/326.pdf)
- [St65] R. Steinberg, *Regular elements of semisimple algebraic groups*,
  Publ. Math. IHÉS 25 (1965), 49–80.
-/

@[expose] public section

open scoped TensorProduct
open CategoryTheory

namespace SerreConjectureII

universe u v

/-! ### Cohomological dimension of fields -/

/-- A field `k` has cohomological dimension at most `d` if the continuous Galois cohomology
$H^n_{\mathrm{cont}}(\operatorname{Gal}(\bar{k}/k), A)$ vanishes for every $n > d$ and every
discrete torsion continuous $\operatorname{Gal}(\bar{k}/k)$-module `A`. -/
def HasCohomologicalDimLe (k : Type u) [Field k] (d : ℕ) : Prop :=
  ∀ (n : ℕ), d < n →
    ∀ (A : TopRep.{u} ℤ (Field.absoluteGaloisGroup k)),
      DiscreteTopology A →
      Continuous (fun p : Field.absoluteGaloisGroup k × A => A.ρ p.1 p.2) →
      IsAddTorsion A →
      Subsingleton (continuousCohomology n A)

/-- Monotonicity of the cohomological dimension bound. -/
@[category API, AMS 12 18 20]
theorem HasCohomologicalDimLe.mono {k : Type u} [Field k] {d₁ d₂ : ℕ}
    (h : d₁ ≤ d₂) (hd : HasCohomologicalDimLe k d₁) : HasCohomologicalDimLe k d₂ :=
  fun n hn => hd n (lt_of_le_of_lt h hn)

/-- The absolute Galois group of an algebraically closed field is trivial. -/
@[category API, AMS 12 20]
theorem subsingleton_absoluteGaloisGroup_of_isAlgClosed (k : Type u) [Field k] [IsAlgClosed k] :
    Subsingleton (Field.absoluteGaloisGroup k) := by
  refine ⟨fun σ τ => AlgEquiv.ext fun x => ?_⟩
  obtain ⟨r, rfl⟩ :=
    (IsAlgClosed.algebraMap_bijective_of_isIntegral (k := k) (K := AlgebraicClosure k)).2 x
  rw [σ.commutes, τ.commutes]

/-- Positive-degree continuous cohomology of a trivial topological group vanishes. -/
@[category API, AMS 18 20]
theorem subsingleton_continuousCohomology_succ_of_subsingleton
    {R : Type*} [Ring R] [TopologicalSpace R]
    {G : Type*} [Group G] [TopologicalSpace G] [IsTopologicalGroup G] [Subsingleton G]
    (A : TopRep R G) (m : ℕ) :
    Subsingleton (continuousCohomology (m + 1) A) := by
  let evalOne (X : TopRep R G) : X.coind₁ ⟶ X :=
    TopRep.ofHom
      { toContinuousLinearMap := ContinuousMap.evalCLM R (1 : G)
        isIntertwining' := fun g => by
          ext f
          have hg : g = 1 := Subsingleton.elim g 1
          subst hg
          simp [ContRepresentation.coind₁] }
  have hsec (X : TopRep R G) :
      CategoryStruct.comp (TopRep.d X 0) (evalOne X) = 𝟙 X := by
    ext x; rfl
  have hd_split (r : ℕ) :
      CategoryStruct.comp (TopRep.d A (r + 1)) (evalOne (TopRep.resolutionX A (r + 1))) +
        CategoryStruct.comp (evalOne (TopRep.resolutionX A r)) (TopRep.d A r) =
      𝟙 (TopRep.resolutionX A (r + 1)) := by
    rw [TopRep.d_succ, Preadditive.sub_comp, ← TopRep.d_zero, hsec]
    have hcomm :
        CategoryStruct.comp ((TopRep.coind₁Functor R G).map (TopRep.d A r))
          (evalOne (TopRep.resolutionX A (r + 1))) =
        CategoryStruct.comp (evalOne (TopRep.resolutionX A r)) (TopRep.d A r) := by
      ext f; rfl
    rw [hcomm, sub_add_cancel]
  let S := (TopRep.homogeneousCochains A).sc' m (m + 1) (m + 2)
  let s₁ : S.X₂ ⟶ S.X₁ :=
    (TopRep.invariantsFunctor R G).map (evalOne (TopRep.resolutionX A (m + 1)))
  let s₂ : S.X₃ ⟶ S.X₂ :=
    (TopRep.invariantsFunctor R G).map (evalOne (TopRep.resolutionX A (m + 2)))
  have hhomot : CategoryStruct.comp S.g s₂ + CategoryStruct.comp s₁ S.f = 𝟙 S.X₂ := by
    ext x
    have h1 : (S.g.hom x).1 = (TopRep.d A (m + 2)).hom x.1 := by
      change (((TopRep.homogeneousCochains A).d (m + 1) (m + 2)).hom x).1 = _
      rw [TopRep.homogeneousCochains.d_apply]
    have h2 : (S.f.hom (s₁.hom x)).1 = (TopRep.d A (m + 1)).hom ((evalOne _).hom x.1) := by
      change (((TopRep.homogeneousCochains A).d m (m + 1)).hom (s₁.hom x)).1 = _
      rw [TopRep.homogeneousCochains.d_apply]
      rfl
    have h3 : (CategoryStruct.comp S.g s₂ + CategoryStruct.comp s₁ S.f).hom x =
        s₂.hom (S.g.hom x) + S.f.hom (s₁.hom x) := rfl
    apply Subtype.ext
    rw [h3]
    change (evalOne _).hom (S.g.hom x).1 + (S.f.hom (s₁.hom x)).1 = x.1
    rw [h1, h2]
    exact congr(($(hd_split (m + 1))).hom x.1)
  have hexact : S.Exact := by
    rw [ShortComplex.exact_iff_iCycles_pOpcycles_zero]
    calc CategoryStruct.comp S.iCycles S.pOpcycles
        = CategoryStruct.comp S.iCycles (CategoryStruct.comp (𝟙 S.X₂) S.pOpcycles) := by simp
      _ = CategoryStruct.comp S.iCycles
            (CategoryStruct.comp (CategoryStruct.comp S.g s₂ +
              CategoryStruct.comp s₁ S.f) S.pOpcycles) := by
          rw [← hhomot]
      _ = CategoryStruct.comp (CategoryStruct.comp S.iCycles S.g)
            (CategoryStruct.comp s₂ S.pOpcycles) +
            CategoryStruct.comp (CategoryStruct.comp S.iCycles s₁)
              (CategoryStruct.comp S.f S.pOpcycles) := by
          rw [Preadditive.add_comp, Preadditive.comp_add, Category.assoc, Category.assoc,
            Category.assoc, Category.assoc]
      _ = 0 := by simp
  have hzero : Limits.IsZero (continuousCohomology (m + 1) A) :=
    ((TopRep.homogeneousCochains A).exactAt_iff_isZero_homology (m + 1)).mp
      ((TopRep.homogeneousCochains A).exactAt_iff' m (m + 1) (m + 2) (by simp) (by simp)
        |>.mpr hexact)
  have hid : (𝟙 (continuousCohomology (m + 1) A) :
      continuousCohomology (m + 1) A ⟶ continuousCohomology (m + 1) A) = 0 :=
    hzero.eq_of_src _ _
  refine ⟨fun x y => ?_⟩
  have hx : x = 0 := by
    have := congr(($(hid)).hom x)
    simpa using this
  have hy : y = 0 := by
    have := congr(($(hid)).hom y)
    simpa using this
  rw [hx, hy]

/-- An algebraically closed field has cohomological dimension $0$ (and hence $\le 2$). -/
@[category API, AMS 12 18 20]
theorem hasCohomologicalDimLe_zero_of_isAlgClosed (k : Type u) [Field k] [IsAlgClosed k] :
    HasCohomologicalDimLe k 0 := by
  intro n hn A _ _ _
  have : Subsingleton (Field.absoluteGaloisGroup k) :=
    subsingleton_absoluteGaloisGroup_of_isAlgClosed k
  obtain ⟨m, rfl⟩ : ∃ m, n = m + 1 := Nat.exists_eq_succ_of_ne_zero (Nat.pos_iff_ne_zero.mp hn)
  exact subsingleton_continuousCohomology_succ_of_subsingleton A m

/-- An algebraically closed field has cohomological dimension at most `2`. -/
@[category API, AMS 12 18 20]
theorem hasCohomologicalDimLe_two_of_isAlgClosed (k : Type u) [Field k] [IsAlgClosed k] :
    HasCohomologicalDimLe k 2 :=
  (hasCohomologicalDimLe_zero_of_isAlgClosed k).mono (by decide)

/-! ### Affine algebraic groups via commutative Hopf algebras -/

/-- The group of `R`-valued points $G(R) = \operatorname{AlgHom}_k(A, R)$ of the affine group
scheme $G = \operatorname{Spec}(A)$ represented by a commutative Hopf algebra `A` over `k`,
equipped with the convolution group structure. -/
abbrev Points (k : Type u) [CommRing k] (A : Type u) [CommRing A] [HopfAlgebra k A]
    (R : Type v) [CommRing R] [Algebra k R] : Type (max u v) :=
  WithConv (A →ₐ[k] R)

/-- The convolution inverse on `R`-valued points of a commutative Hopf algebra `A` over `k`,
given by precomposition with the antipode. -/
noncomputable instance instInvPoints (k : Type u) [CommRing k] (A : Type u) [CommRing A]
    [HopfAlgebra k A] (R : Type v) [CommRing R] [Algebra k R] : Inv (Points k A R) where
  inv f := WithConv.toConv <| f.ofConv.comp (HopfAlgebra.antipodeAlgHom k A)

/-- The convolution group structure on `R`-valued points of a commutative Hopf algebra `A`
over `k`. -/
noncomputable instance instGroupPoints (k : Type u) [CommRing k] (A : Type u) [CommRing A]
    [HopfAlgebra k A] (R : Type v) [CommRing R] [Algebra k R] : Group (Points k A R) where
  inv_mul_cancel f := by
    have H : (Algebra.TensorProduct.lmul' k).comp
        (Algebra.TensorProduct.map f.ofConv f.ofConv) =
        f.ofConv.comp (Algebra.TensorProduct.lmul' k) := by
      ext <;> simp
    trans WithConv.toConv <|
        ((Algebra.TensorProduct.lmul' k).comp
          (Algebra.TensorProduct.map f.ofConv f.ofConv)).comp
        ((Algebra.TensorProduct.map (HopfAlgebra.antipodeAlgHom k A) (.id _ _)).comp
          (Bialgebra.comulAlgHom k A))
    · rw [AlgHom.comp_assoc,
        ← AlgHom.comp_assoc (Algebra.TensorProduct.map f.ofConv f.ofConv),
        ← Algebra.TensorProduct.map_comp]
      rfl
    rw [H, AlgHom.comp_assoc, WithConv.ext_iff, ← AlgHom.toLinearMap_injective.eq_iff]
    change f.ofConv.toLinearMap.comp
        (WithConv.toConv (HopfAlgebra.antipode k (A := A)) *
          WithConv.toConv LinearMap.id).ofConv =
      WithConv.ofConv (1 : WithConv <| A →ₗ[k] R)
    rw [LinearMap.antipode_mul_id]
    ext
    simp

/-- A Hopf algebra homomorphism `φ : A →ₐc[k] B` induces a contravariant group homomorphism
$H(R) \to G(R)$ on `R`-valued points by precomposition. -/
noncomputable def mapPoints (k : Type u) [CommRing k] {A B : Type u} [CommRing A]
    [HopfAlgebra k A] [CommRing B] [HopfAlgebra k B] (φ : A →ₐc[k] B)
    {R : Type v} [CommRing R] [Algebra k R] : Points k B R →* Points k A R where
  toFun f := WithConv.toConv (f.ofConv.comp φ.toAlgHom)
  map_one' := by
    apply WithConv.ext
    ext a
    simp [AlgHom.convOne_def]
  map_mul' f g := by
    apply WithConv.ext
    exact AlgHom.convMul_comp_bialgHom_distrib f g φ

/-- A `k`-algebra homomorphism `h : R →ₐ[k] S` induces a covariant group homomorphism
$G(R) \to G(S)$ on points by postcomposition. -/
noncomputable def pushPoints (k : Type u) [CommRing k] (A : Type u) [CommRing A]
    [HopfAlgebra k A] {R S : Type v} [CommRing R] [Algebra k R] [CommRing S] [Algebra k S]
    (h : R →ₐ[k] S) : Points k A R →* Points k A S where
  toFun f := WithConv.toConv (h.comp f.ofConv)
  map_one' := by
    apply WithConv.ext
    ext a
    simp [AlgHom.convOne_def]
  map_mul' f g := by
    apply WithConv.ext
    exact AlgHom.comp_convMul_distrib h f g

/-- The Galois action of $\operatorname{Gal}(\bar{k}/k)$ on $G(\bar{k})$ by postcomposition. -/
noncomputable def galoisAction (k : Type u) [Field k] (A : Type u) [CommRing A] [HopfAlgebra k A]
    (σ : Field.absoluteGaloisGroup k) :
    Points k A (AlgebraicClosure k) →* Points k A (AlgebraicClosure k) :=
  pushPoints k A σ.toAlgHom

/-- The identity element of $\operatorname{Gal}(\bar{k}/k)$ acts trivially on $G(\bar{k})$. -/
@[category API, AMS 12 20]
theorem galoisAction_one (k : Type u) [Field k] (A : Type u) [CommRing A] [HopfAlgebra k A]
    (g : Points k A (AlgebraicClosure k)) :
    galoisAction k A 1 g = g := by
  apply WithConv.ext
  ext a
  rfl

/-- Compatibility of the Galois action on $G(\bar{k})$ with composition in
$\operatorname{Gal}(\bar{k}/k)$. -/
@[category API, AMS 12 20]
theorem galoisAction_mul (k : Type u) [Field k] (A : Type u) [CommRing A] [HopfAlgebra k A]
    (σ τ : Field.absoluteGaloisGroup k) (g : Points k A (AlgebraicClosure k)) :
    galoisAction k A (σ * τ) g = galoisAction k A σ (galoisAction k A τ g) := by
  apply WithConv.ext
  ext a
  rfl

/-- A Hopf algebra homomorphism `π : A →ₐc[K] B` (corresponding to a closed subgroup
$N = \operatorname{Spec}(B) \hookrightarrow G = \operatorname{Spec}(A)$ when `π` is surjective)
defines a normal subgroup scheme if $N(R) \trianglelefteq G(R)$ for every `K`-algebra `R`. -/
def IsNormalSubgroupHom {K A B : Type u} [CommRing K] [CommRing A] [HopfAlgebra K A]
    [CommRing B] [HopfAlgebra K B] (π : A →ₐc[K] B) : Prop :=
  ∀ (R : Type u) [CommRing R] [Algebra K R] (g : Points K A R) (n : Points K B R),
    g * mapPoints K π n * g⁻¹ ∈ Set.range (mapPoints K π)

/-- A smooth connected affine algebraic group $G = \operatorname{Spec}(A)$ over `k` is
**semisimple** if its base change $G_{\bar{k}}$ has no nontrivial smooth connected commutative
normal closed subgroup. -/
def IsSemisimple (k : Type u) [Field k] (A : Type u) [CommRing A] [HopfAlgebra k A] : Prop :=
  ∀ (B : Type u) [CommRing B] [HopfAlgebra (AlgebraicClosure k) B]
    [Algebra.Smooth (AlgebraicClosure k) B] [IsDomain B]
    [Coalgebra.IsCocomm (AlgebraicClosure k) B]
    (π : AlgebraicClosure k ⊗[k] A →ₐc[AlgebraicClosure k] B),
    Function.Surjective π →
    IsNormalSubgroupHom π →
    Function.Bijective (algebraMap (AlgebraicClosure k) B)

/-- A Hopf algebra homomorphism `φ : A →ₐc[K] B` represents a **central isogeny**
$\operatorname{Spec}(B) \to \operatorname{Spec}(A)$ of smooth connected algebraic groups over `K`
if `φ` is injective, makes `B` a finite `A`-module, and its scheme-theoretic kernel is central in
$\operatorname{Spec}(B)$ on all `R`-points. -/
def IsCentralIsogeny {K A B : Type u} [CommRing K] [CommRing A] [HopfAlgebra K A]
    [CommRing B] [HopfAlgebra K B] (φ : A →ₐc[K] B) : Prop :=
  Function.Injective φ ∧
    (letI : Algebra A B := φ.toAlgHom.toRingHom.toAlgebra
     Module.Finite A B) ∧
    ∀ (R : Type u) [CommRing R] [Algebra K R] (x h : Points K B R),
      mapPoints K φ x = 1 → x * h = h * x

/-- A smooth connected semisimple algebraic group $G = \operatorname{Spec}(A)$ over `k` is
**simply connected** if every central isogeny $H \to G_{\bar{k}}$ from a smooth connected
algebraic group `H` over $\bar{k}$ is an isomorphism. -/
def IsSimplyConnected (k : Type u) [Field k] (A : Type u) [CommRing A] [HopfAlgebra k A] : Prop :=
  ∀ (B : Type u) [CommRing B] [HopfAlgebra (AlgebraicClosure k) B]
    [Algebra.Smooth (AlgebraicClosure k) B] [IsDomain B]
    (φ : AlgebraicClosure k ⊗[k] A →ₐc[AlgebraicClosure k] B),
    IsCentralIsogeny φ → Function.Bijective φ

/-! ### Non-abelian Galois 1-cocycles and $H^1(k, G)$ -/

/-- A continuous (locally constant) non-abelian 1-cocycle
$c : \operatorname{Gal}(\bar{k}/k) \to G(\bar{k})$ for the algebraic group
$G = \operatorname{Spec}(A)$ over `k`. -/
@[ext]
structure OneCocycle (k : Type u) [Field k] (A : Type u) [CommRing A] [HopfAlgebra k A] where
  /-- The underlying map $\operatorname{Gal}(\bar{k}/k) \to G(\bar{k})$. -/
  toFun : Field.absoluteGaloisGroup k → Points k A (AlgebraicClosure k)
  /-- Continuity of `toFun` with respect to the Krull topology on $\operatorname{Gal}(\bar{k}/k)$
  and the discrete topology on $G(\bar{k})$. -/
  isLocallyConstant : IsLocallyConstant toFun
  /-- The 1-cocycle identity $c(\sigma \tau) = c(\sigma) \cdot \sigma(c(\tau))$. -/
  cocycle' : ∀ σ τ, toFun (σ * τ) = toFun σ * galoisAction k A σ (toFun τ)

namespace OneCocycle

variable {k : Type u} [Field k] {A : Type u} [CommRing A] [HopfAlgebra k A]

instance : CoeFun (OneCocycle k A)
    (fun _ => Field.absoluteGaloisGroup k → Points k A (AlgebraicClosure k)) :=
  ⟨OneCocycle.toFun⟩

/-- The trivial 1-cocycle $\sigma \mapsto 1$. -/
noncomputable instance : One (OneCocycle k A) where
  one :=
    { toFun := fun _ => 1
      isLocallyConstant := IsLocallyConstant.const 1
      cocycle' := fun _ _ => by simp }

/-- Evaluation of the trivial 1-cocycle at any Galois automorphism is $1$. -/
@[category API, AMS 12 20, simp]
theorem one_apply (σ : Field.absoluteGaloisGroup k) : (1 : OneCocycle k A) σ = 1 := rfl

/-- Every 1-cocycle maps the identity automorphism to $1 \in G(\bar{k})$. -/
@[category API, AMS 12 20]
theorem map_one (c : OneCocycle k A) : c 1 = 1 := by
  have h := c.cocycle' 1 1
  rw [one_mul, galoisAction_one] at h
  exact mul_left_cancel (h.symm.trans (mul_one (c 1)).symm)

/-- When a 1-cocycle takes values fixed by the Galois action, it is a group homomorphism. -/
@[category API, AMS 12 20]
theorem map_mul_of_fixed (c : OneCocycle k A)
    (hfix : ∀ σ τ, galoisAction k A σ (c τ) = c τ) (σ τ : Field.absoluteGaloisGroup k) :
    c (σ * τ) = c σ * c τ := by
  rw [c.cocycle', hfix]

/-- Two 1-cocycles $c_1, c_2 \in Z^1(k, G)$ are cohomologous if there exists $g \in G(\bar{k})$
with $c_2(\sigma) = g^{-1} c_1(\sigma) \sigma(g)$ for all $\sigma$. -/
def IsCohomologous (c₁ c₂ : OneCocycle k A) : Prop :=
  ∃ g : Points k A (AlgebraicClosure k),
    ∀ σ, c₂ σ = g⁻¹ * c₁ σ * galoisAction k A σ g

/-- A 1-cocycle is cohomologous to the trivial cocycle iff it is a coboundary
$\sigma \mapsto g^{-1} \sigma(g)$. -/
@[category API, AMS 12 20]
theorem isCohomologous_one_iff (c : OneCocycle k A) :
    IsCohomologous 1 c ↔
      ∃ g : Points k A (AlgebraicClosure k), ∀ σ, c σ = g⁻¹ * galoisAction k A σ g := by
  simp [IsCohomologous]

/-- Being cohomologous is an equivalence relation on continuous 1-cocycles. -/
@[category API, AMS 12 20]
theorem equivalence_isCohomologous : Equivalence (IsCohomologous (k := k) (A := A)) where
  refl c := ⟨1, fun σ => by simp⟩
  symm := by
    rintro c₁ c₂ ⟨g, hg⟩
    refine ⟨g⁻¹, fun σ => ?_⟩
    rw [hg σ, inv_inv, map_inv]
    group
  trans := by
    rintro c₁ c₂ c₃ ⟨g, hg⟩ ⟨h, hh⟩
    refine ⟨g * h, fun σ => ?_⟩
    rw [hh σ, hg σ, mul_inv_rev, map_mul]
    group

/-- The cohomology equivalence relation on continuous 1-cocycles. -/
def cocycleSetoid (k : Type u) [Field k] (A : Type u) [CommRing A] [HopfAlgebra k A] :
    Setoid (OneCocycle k A) :=
  ⟨IsCohomologous, equivalence_isCohomologous⟩

end OneCocycle

/-- The first Galois cohomology pointed set $H^1(k, G)$ of the algebraic group
$G = \operatorname{Spec}(A)$ over `k`. -/
def GaloisH1 (k : Type u) [Field k] (A : Type u) [CommRing A] [HopfAlgebra k A] : Type u :=
  Quotient (OneCocycle.cocycleSetoid k A)

/-- The distinguished trivial class in $H^1(k, G)$. -/
noncomputable instance (k : Type u) [Field k] (A : Type u) [CommRing A] [HopfAlgebra k A] :
    One (GaloisH1 k A) where
  one := Quotient.mk (OneCocycle.cocycleSetoid k A) 1

/-! ### Main conjecture and classical variants -/

/--
**Serre's conjecture II** (1962). Let $k$ be a perfect field of cohomological dimension
$\operatorname{cd}(k) \le 2$, and let $G = \operatorname{Spec}(A)$ be a simply connected
semisimple linear algebraic group over $k$. Then $H^1(k, G)$ is trivial.
-/
@[category research open, AMS 11 12 20]
theorem serre_conjecture_ii
    (k : Type u) [Field k] [PerfectField k] (hcd : HasCohomologicalDimLe k 2)
    (A : Type u) [CommRing A] [HopfAlgebra k A]
    [Algebra.Smooth k A] [IsDomain (AlgebraicClosure k ⊗[k] A)]
    (hss : IsSemisimple k A) (hsc : IsSimplyConnected k A) :
    Subsingleton (GaloisH1 k A) := by
  sorry

/--
**Steinberg's theorem** (Serre's conjecture I, [St65]). If $k$ is a perfect field of cohomological
dimension $\operatorname{cd}(k) \le 1$, then $H^1(k, G)$ is trivial for every smooth connected
linear algebraic group $G = \operatorname{Spec}(A)$ over $k$.
-/
@[category research solved, AMS 11 12 20]
theorem serre_conjecture_ii.variants.cohomologicalDim_le_one
    (k : Type u) [Field k] [PerfectField k] (hcd : HasCohomologicalDimLe k 1)
    (A : Type u) [CommRing A] [HopfAlgebra k A]
    [Algebra.Smooth k A] [IsDomain (AlgebraicClosure k ⊗[k] A)] :
    Subsingleton (GaloisH1 k A) := by
  sorry

/--
**Converse of Serre's conjecture II.** If $k$ is a perfect field such that $H^1(k, G)$ is trivial
for every simply connected semisimple linear algebraic group $G$ over $k$, then
$\operatorname{cd}(k) \le 2$.
-/
@[category research solved, AMS 11 12 20]
theorem serre_conjecture_ii.variants.converse
    (k : Type u) [Field k] [PerfectField k]
    (h : ∀ (A : Type u) [CommRing A] [HopfAlgebra k A]
      [Algebra.Smooth k A] [IsDomain (AlgebraicClosure k ⊗[k] A)],
      IsSemisimple k A → IsSimplyConnected k A → Subsingleton (GaloisH1 k A)) :
    HasCohomologicalDimLe k 2 := by
  sorry

/-! ### Non-abelian Hilbert's Theorem 90 for $\mathrm{SL}_n$ -/

/-- Entrywise action of $\operatorname{Gal}(\bar{k}/k)$ on $\mathrm{SL}_n(\bar{k})$. -/
noncomputable def slGaloisAction (k : Type u) [Field k] (n : ℕ)
    (σ : Field.absoluteGaloisGroup k) :
    Matrix.SpecialLinearGroup (Fin n) (AlgebraicClosure k) →*
      Matrix.SpecialLinearGroup (Fin n) (AlgebraicClosure k) :=
  Matrix.SpecialLinearGroup.map σ.toRingHom

/-- A continuous 1-cocycle $\operatorname{Gal}(\bar{k}/k) \to \mathrm{SL}_n(\bar{k})$. -/
structure SLOneCocycle (k : Type u) [Field k] (n : ℕ) where
  /-- The underlying map $\operatorname{Gal}(\bar{k}/k) \to \mathrm{SL}_n(\bar{k})$. -/
  toFun : Field.absoluteGaloisGroup k → Matrix.SpecialLinearGroup (Fin n) (AlgebraicClosure k)
  /-- Continuity with respect to the Krull topology and the discrete topology on
  $\mathrm{SL}_n(\bar{k})$. -/
  isLocallyConstant : IsLocallyConstant toFun
  /-- The 1-cocycle identity $c(\sigma \tau) = c(\sigma) \cdot \sigma(c(\tau))$. -/
  cocycle' : ∀ σ τ, toFun (σ * τ) = toFun σ * slGaloisAction k n σ (toFun τ)

/--
**Hilbert's Theorem 90 for $\mathrm{SL}_n$.** For any field $k$ and any $n \in \mathbb{N}$,
every continuous 1-cocycle $\operatorname{Gal}(\bar{k}/k) \to \mathrm{SL}_n(\bar{k})$ is a
coboundary (hence $H^1(k, \mathrm{SL}_n) = 1$, confirming Serre's conjecture II for the split
type $A_{n-1}$ groups $\mathrm{SL}_n$ over every field).
-/
@[category textbook, AMS 11 12 20]
theorem sl_hilbert90 (k : Type u) [Field k] (n : ℕ) (c : SLOneCocycle k n) :
    ∃ g : Matrix.SpecialLinearGroup (Fin n) (AlgebraicClosure k),
      ∀ σ, c.toFun σ = g⁻¹ * slGaloisAction k n σ g := by
  sorry

/-! ### Sanity checks and unit tests -/

/-- Over an algebraically closed field, $H^1(k, G)$ is trivial for every affine algebraic group
$G = \operatorname{Spec}(A)$. -/
@[category test, AMS 12 20]
theorem subsingleton_galoisH1_of_isAlgClosed (k : Type u) [Field k] [IsAlgClosed k]
    (A : Type u) [CommRing A] [HopfAlgebra k A] :
    Subsingleton (GaloisH1 k A) := by
  have : Subsingleton (Field.absoluteGaloisGroup k) :=
    subsingleton_absoluteGaloisGroup_of_isAlgClosed k
  refine ⟨fun x y => Quotient.inductionOn₂ x y fun c₁ c₂ => Quotient.sound ?_⟩
  refine ⟨1, fun σ => ?_⟩
  have hσ : σ = 1 := Subsingleton.elim σ 1
  subst hσ
  simp [OneCocycle.map_one]

/-- The trivial algebraic group $G = \operatorname{Spec}(k)$ is semisimple. -/
@[category test, AMS 12 20]
theorem isSemisimple_trivial (k : Type u) [Field k] : IsSemisimple k k := by
  intro B _ _ _ _ _ π hπ _
  refine ⟨(algebraMap (AlgebraicClosure k) B).injective, fun b => ?_⟩
  obtain ⟨t, rfl⟩ := hπ b
  let e : AlgebraicClosure k ⊗[k] k ≃ₐ[AlgebraicClosure k] AlgebraicClosure k :=
    Algebra.TensorProduct.rid k (AlgebraicClosure k) (AlgebraicClosure k)
  refine ⟨e t, ?_⟩
  have ht : t = algebraMap (AlgebraicClosure k) (AlgebraicClosure k ⊗[k] k) (e t) := by
    apply e.injective
    simp [e]
  conv_rhs => rw [ht]
  exact (π.toAlgHom.commutes (e t)).symm

/-- The trivial algebraic group $G = \operatorname{Spec}(k)$ is simply connected. -/
@[category test, AMS 12 20]
theorem isSimplyConnected_trivial (k : Type u) [Field k] : IsSimplyConnected k k := by
  intro B _ _ _ _ φ ⟨hinj, hfin, _⟩
  refine ⟨hinj, fun b => ?_⟩
  let _ : Algebra (AlgebraicClosure k ⊗[k] k) B := φ.toAlgHom.toRingHom.toAlgebra
  let e : AlgebraicClosure k ≃ₐ[AlgebraicClosure k] AlgebraicClosure k ⊗[k] k :=
    (Algebra.TensorProduct.rid k (AlgebraicClosure k) (AlgebraicClosure k)).symm
  have hfinK : Module.Finite (AlgebraicClosure k) B := by
    have : IsScalarTower (AlgebraicClosure k) (AlgebraicClosure k ⊗[k] k) B :=
      IsScalarTower.of_algebraMap_eq' (R := AlgebraicClosure k)
        (S := AlgebraicClosure k ⊗[k] k) (A := B) (by
          ext r
          exact (φ.toAlgHom.commutes r).symm)
    have : Module.Finite (AlgebraicClosure k) (AlgebraicClosure k ⊗[k] k) :=
      Module.Finite.equiv e.toLinearEquiv
    exact Module.Finite.trans (AlgebraicClosure k ⊗[k] k) B
  have : Algebra.IsIntegral (AlgebraicClosure k) B := Algebra.IsIntegral.of_finite _ _
  obtain ⟨r, hr⟩ :=
    (IsAlgClosed.algebraMap_bijective_of_isIntegral (k := AlgebraicClosure k) (K := B)).2 b
  refine ⟨e r, ?_⟩
  change φ (r ⊗ₜ[k] 1) = b
  rw [← hr]
  exact φ.toAlgHom.commutes r

/-- The first Galois cohomology of the trivial algebraic group $G = \operatorname{Spec}(k)$
is trivial for every field `k`. -/
@[category test, AMS 12 20]
theorem subsingleton_galoisH1_trivial (k : Type u) [Field k] :
    Subsingleton (GaloisH1 k k) := by
  have : Subsingleton (Points k k (AlgebraicClosure k)) :=
    ⟨fun f g => WithConv.ext <| AlgHom.ext fun x => by
      simpa [Algebra.algebraMap_self] using
        (f.ofConv.commutes x).trans (g.ofConv.commutes x).symm⟩
  refine ⟨fun x y => Quotient.inductionOn₂ x y fun c₁ c₂ => Quotient.sound ?_⟩
  exact ⟨1, fun σ => Subsingleton.elim _ _⟩

/-- Hilbert's Theorem 90 holds trivially for $\mathrm{SL}_1$. -/
@[category test, AMS 11 12 20]
theorem sl_hilbert90_one (k : Type u) [Field k] (c : SLOneCocycle k 1) :
    ∃ g : Matrix.SpecialLinearGroup (Fin 1) (AlgebraicClosure k),
      ∀ σ, c.toFun σ = g⁻¹ * slGaloisAction k 1 σ g := by
  refine ⟨1, fun σ => ?_⟩
  simp only [inv_one, map_one, mul_one]
  ext i j
  fin_cases i; fin_cases j
  have hdet := (c.toFun σ).2
  simpa [Matrix.det_fin_one] using hdet

end SerreConjectureII
