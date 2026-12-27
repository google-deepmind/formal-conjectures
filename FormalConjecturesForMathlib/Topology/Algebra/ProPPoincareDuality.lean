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

public import Mathlib

/-!
# Pro-$p$ groups and pro-$p$ Poincaré duality

This file collects the shared definitions used by the Kourovka Notebook questions on pro-$p$
Poincaré duality groups: the pro-$p$ completion of a discrete group, free pro-$p$ groups, the
completed group algebra $\mathbb{F}_p[[G]]$, continuous cohomology, and the predicate
`IsProPPD` for pro-$p$ Poincaré duality groups of dimension $n$. Open normal subgroups are
represented by Mathlib's `OpenNormalSubgroup`.

*References:*
- P. Symonds and T. Weigel, *Cohomology of $p$-adic analytic groups*, in New Horizons in
  Pro-$p$ Groups, Birkhäuser, 2000, 349–410.
- J. Neukirch, A. Schmidt and K. Wingberg, *Cohomology of Number Fields*, 2nd ed., Springer,
  2008, `III.7.
-/

@[expose] public section

open CategoryTheory

/-- A normal subgroup of $p$-power index. -/
structure PPowerNormal (p : ℕ) (Γ : Type*) [Group Γ] where
  /-- The underlying subgroup. -/
  carrier : Subgroup Γ
  /-- The subgroup is normal. -/
  normal' : carrier.Normal
  /-- The index is a power of $p$. -/
  index_eq : ∃ k : ℕ, carrier.index = p ^ k

attribute [instance] PPowerNormal.normal'

/-- The quotient map induced by an inclusion of normal subgroups. -/
def quotientIncl {G : Type*} [Group G] {N M : Subgroup G} [N.Normal] [M.Normal]
    (h : N ≤ M) : G ⧸ N →* G ⧸ M :=
  QuotientGroup.map N M (MonoidHom.id G) (by simpa using h)

/-- A profinite group is a pro-$p$ group when every quotient by an open normal subgroup is a
$p$-group. -/
def IsProP (p : ℕ) (G : Type*) [Group G] [TopologicalSpace G] : Prop :=
  ∀ N : OpenNormalSubgroup G, IsPGroup p (G ⧸ N.toSubgroup)

/-- Compatible families in the inverse system of $p$-power quotients. -/
def completionSubgroup (p : ℕ) (Γ : Type*) [Group Γ] :
    Subgroup (∀ N : PPowerNormal p Γ, Γ ⧸ N.carrier) where
  carrier := {f | ∀ (N M : PPowerNormal p Γ) (h : N.carrier ≤ M.carrier),
    quotientIncl h (f N) = f M}
  mul_mem' := by
    intro f g hf hg N M h
    simp [hf N M h, hg N M h]
  one_mem' := by
    intro N M h
    simp
  inv_mem' := by
    intro f hf N M h
    simp [hf N M h]

/-- The pro-$p$ completion of a discrete group. -/
abbrev ProPCompletion (p : ℕ) (Γ : Type*) [Group Γ] :=
  completionSubgroup p Γ

/-- The free pro-$p$ group of rank $n$. -/
abbrev FreeProP (p n : ℕ) :=
  ProPCompletion p (FreeGroup (Fin n))

instance (p n : ℕ) (N : PPowerNormal p (FreeGroup (Fin n))) :
    TopologicalSpace (FreeGroup (Fin n) ⧸ N.carrier) := ⊥

instance (p n : ℕ) (N : PPowerNormal p (FreeGroup (Fin n))) :
    DiscreteTopology (FreeGroup (Fin n) ⧸ N.carrier) := ⟨rfl⟩

instance (p n : ℕ) (N : PPowerNormal p (FreeGroup (Fin n))) :
    IsTopologicalGroup (FreeGroup (Fin n) ⧸ N.carrier) where
  continuous_mul := continuous_of_discreteTopology
  continuous_inv := continuous_of_discreteTopology

/-- Compatible families in the inverse system of finite group algebras. -/
noncomputable def completedSubgroup (p : ℕ) (G : Type*) [Group G] [TopologicalSpace G] :
    AddSubgroup (∀ N : OpenNormalSubgroup G, MonoidAlgebra (ZMod p) (G ⧸ N.toSubgroup)) where
  carrier := {f | ∀ (N M : OpenNormalSubgroup G) (h : N.toSubgroup ≤ M.toSubgroup),
    MonoidAlgebra.mapDomainAlgHom (ZMod p) (ZMod p) (quotientIncl h) (f N) = f M}
  add_mem' := by
    intro f g hf hg N M h
    change MonoidAlgebra.mapDomainAlgHom (ZMod p) (ZMod p) (quotientIncl h) (f N + g N) =
      f M + g M
    rw [map_add, hf N M h, hg N M h]
  zero_mem' := by
    intro N M h
    simp
  neg_mem' := by
    intro f hf N M h
    change MonoidAlgebra.mapDomainAlgHom (ZMod p) (ZMod p) (quotientIncl h) (-f N) = -f M
    rw [map_neg, hf N M h]

/-- The completed group algebra $\mathbb{F}_p[[G]]$. -/
noncomputable abbrev CompletedGroupAlgebra (p : ℕ) (G : Type*) [Group G] [TopologicalSpace G] :=
  completedSubgroup p G

namespace CompletedGroupAlgebra

variable {p : ℕ} {G : Type*} [Group G] [TopologicalSpace G]

noncomputable instance (N : OpenNormalSubgroup G) :
    TopologicalSpace (MonoidAlgebra (ZMod p) (G ⧸ N.toSubgroup)) := ⊥

instance (N : OpenNormalSubgroup G) : DiscreteTopology (MonoidAlgebra (ZMod p) (G ⧸ N.toSubgroup)) :=
  ⟨rfl⟩

noncomputable instance : Module (ZMod p) (CompletedGroupAlgebra p G) :=
  inferInstanceAs (Module (ZMod p) (completedSubgroup p G))

/-- Left multiplication by a group element on one finite group algebra. -/
noncomputable def leftMulQuot (g : G) (N : OpenNormalSubgroup G)
    (x : MonoidAlgebra (ZMod p) (G ⧸ N.toSubgroup)) :
    MonoidAlgebra (ZMod p) (G ⧸ N.toSubgroup) :=
  MonoidAlgebra.single (QuotientGroup.mk g : G ⧸ N.toSubgroup) 1 * x

/-- Left multiplication by a group element on the completed group algebra. -/
noncomputable def leftMul (g : G) (f : CompletedGroupAlgebra p G) : CompletedGroupAlgebra p G :=
  ⟨fun N => leftMulQuot g N (f.1 N), by
    intro N M h
    have hf := f.2 N M h
    change MonoidAlgebra.mapDomainAlgHom (ZMod p) (ZMod p) (quotientIncl h)
        (leftMulQuot g N (f.1 N)) = leftMulQuot g M (f.1 M)
    simp only [leftMulQuot, map_mul]
    have hsingle :
        MonoidAlgebra.mapDomainAlgHom (ZMod p) (ZMod p) (quotientIncl h)
            (MonoidAlgebra.single (QuotientGroup.mk g : G ⧸ N.toSubgroup) (1 : ZMod p)) =
          MonoidAlgebra.single (QuotientGroup.mk g : G ⧸ M.toSubgroup) (1 : ZMod p) := by
      simp [MonoidAlgebra.mapDomainAlgHom, quotientIncl, QuotientGroup.map_mk]
    rw [hsingle, hf]⟩

lemma leftMul_add (g : G) (f₁ f₂ : CompletedGroupAlgebra p G) :
    leftMul g (f₁ + f₂) = leftMul g f₁ + leftMul g f₂ := by
  apply Subtype.ext
  funext N
  change leftMulQuot g N ((f₁ + f₂).1 N) =
    leftMulQuot g N (f₁.1 N) + leftMulQuot g N (f₂.1 N)
  simp [leftMulQuot, mul_add]

lemma leftMul_smul (g : G) (c : ZMod p) (f : CompletedGroupAlgebra p G) :
    leftMul g (c • f) = c • leftMul g f := by
  apply Subtype.ext
  funext N
  change leftMulQuot g N ((c • f).1 N) = c • leftMulQuot g N (f.1 N)
  simp [leftMulQuot]

lemma continuous_leftMul (g : G) : Continuous (leftMul (p := p) (G := G) g) := by
  refine Continuous.subtype_mk ?_ _
  refine continuous_pi fun N => ?_
  exact continuous_of_discreteTopology.comp ((continuous_apply N).comp continuous_subtype_val)

/-- Left multiplication as a continuous linear endomorphism. -/
noncomputable def leftMulCLM (g : G) :
    CompletedGroupAlgebra p G →L[ZMod p] CompletedGroupAlgebra p G where
  toFun := leftMul g
  map_add' := leftMul_add g
  map_smul' := leftMul_smul g
  cont := continuous_leftMul g

lemma leftMul_one (f : CompletedGroupAlgebra p G) : leftMul (1 : G) f = f := by
  apply Subtype.ext
  funext N
  change MonoidAlgebra.single (1 : G ⧸ N.toSubgroup) (1 : ZMod p) * f.1 N = f.1 N
  rw [← MonoidAlgebra.one_def, one_mul]

lemma leftMul_mul (g h : G) (f : CompletedGroupAlgebra p G) :
    leftMul (g * h) f = leftMul g (leftMul h f) := by
  apply Subtype.ext
  funext N
  change MonoidAlgebra.single (QuotientGroup.mk (g * h) : G ⧸ N.toSubgroup) (1 : ZMod p) * f.1 N =
    MonoidAlgebra.single (QuotientGroup.mk g : G ⧸ N.toSubgroup) 1 *
      (MonoidAlgebra.single (QuotientGroup.mk h : G ⧸ N.toSubgroup) 1 * f.1 N)
  rw [QuotientGroup.mk_mul, ← mul_assoc, MonoidAlgebra.single_mul_single, one_mul]

instance : ContinuousSMul (ZMod p) (CompletedGroupAlgebra p G) where
  continuous_smul := by
    refine Continuous.subtype_mk ?_ _
    refine continuous_pi fun N => ?_
    refine (continuous_prod_of_discrete_left (α := ZMod p)).2 fun c => ?_
    let proj : CompletedGroupAlgebra p G → MonoidAlgebra (ZMod p) (G ⧸ N.toSubgroup) :=
      fun f => f.1 N
    have hproj : Continuous proj := (continuous_apply N).comp continuous_subtype_val
    have hsmul : Continuous fun x : MonoidAlgebra (ZMod p) (G ⧸ N.toSubgroup) => c • x :=
      continuous_of_discreteTopology
    exact hsmul.comp hproj

/-- The continuous representation of $G$ on $\mathbb{F}_p[[G]]$ by left multiplication. -/
noncomputable def leftRegular : ContRepresentation (ZMod p) G (CompletedGroupAlgebra p G) :=
  ContRepresentation.ofMonoidHom
    { toFun := leftMulCLM
      map_one' := by
        apply ContinuousLinearMap.ext
        intro f
        exact leftMul_one f
      map_mul' := by
        intro g h
        apply ContinuousLinearMap.ext
        intro f
        exact leftMul_mul g h f }

end CompletedGroupAlgebra

/-- The topological representation of $G$ on $\mathbb{F}_p[[G]]$. -/
noncomputable def completedRep (p : ℕ) (G : Type) [Group G] [TopologicalSpace G] :
    TopRep (ZMod p) G :=
  TopRep.of CompletedGroupAlgebra.leftRegular

instance (p : ℕ) : ContinuousSMul (ZMod p) (ZMod p) :=
  ⟨continuous_of_discreteTopology⟩

instance (p : ℕ) : IsTopologicalAddGroup (ZMod p) where
  continuous_add := continuous_of_discreteTopology
  continuous_neg := continuous_of_discreteTopology

/-- The trivial continuous representation of $G$ on $\mathbb{F}_p$. -/
noncomputable def trivialFp (p : ℕ) (G : Type) [Group G] : TopRep (ZMod p) G :=
  TopRep.of (ContRepresentation.trivial (ZMod p) G (ZMod p))

/-- Continuous cohomology with trivial $\mathbb{F}_p$ coefficients. -/
noncomputable abbrev cohomologyFp (p : ℕ) (G : Type) [Group G] [TopologicalSpace G]
    [IsTopologicalGroup G] (n : ℕ) :=
  continuousCohomology (k := ZMod p) (G := G) n (trivialFp p G)

/-- Continuous cohomology with coefficients in the completed group algebra. -/
noncomputable abbrev completedCohomology (p : ℕ) (G : Type) [Group G] [TopologicalSpace G]
    [IsTopologicalGroup G] (n : ℕ) :=
  continuousCohomology (k := ZMod p) (G := G) n (completedRep p G)

/-- A pro-$p$ group is a Poincaré duality group of dimension $n$ when its cohomological
dimension is $n$, the groups $H^k(G,\mathbb{F}_p)$ are finite, and the cohomology of the completed
group algebra is concentrated in degree $n$, where it is isomorphic to $\mathbb{F}_p$.

The conditions below follow the characterisation of Poincaré duality groups among pro-$p$
groups by cohomological dimension and the dualizing module, as in Symonds--Weigel,
*Cohomology of $p$-adic analytic groups*, §4, and in J. Neukirch, A. Schmidt and
K. Wingberg, *Cohomology of Number Fields*, 2nd ed., Springer, 2008, §III.7.
For a pro-$p$ group the continuous cohomological dimension is detected by the trivial
module $\mathbb{F}_p$: $\mathrm{cd}_p(G) \le n$ if and only if $H^{n+1}(G,\mathbb{F}_p) = 0$.
So $H^n(G,\mathbb{F}_p) \ne 0$ and $H^{n+1}(G,\mathbb{F}_p) = 0$ say exactly that
$\mathrm{cd}_p(G) = n$, and then $H^k(G,\mathbb{F}_p[[G]])$ vanishes for every $k > n$.
The dualizing module of a pro-$p$ group of cohomological dimension $n$ is
$H^n(G,\mathbb{F}_p[[G]])$, and the group is a Poincaré duality group of dimension $n$
precisely when this module is isomorphic to $\mathbb{F}_p$ and
$H^k(G,\mathbb{F}_p[[G]]) = 0$ for $k \ne n$. Degree $0$ vanishes for infinite $G$ because
$\mathbb{F}_p[[G]]^G = 0$ then, and a finite pro-$p$ Poincaré duality group has dimension
$0$. So checking the completed coefficients only in degrees $1$ through $n - 1$ suffices. -/
def IsProPPD (p n : ℕ) (G : Type) [Group G] [TopologicalSpace G] [IsTopologicalGroup G] :
    Prop :=
  ¬ Subsingleton (cohomologyFp p G n) ∧
    Subsingleton (cohomologyFp p G (n + 1)) ∧
      (∀ k ≤ n, Finite (cohomologyFp p G k)) ∧
        (∀ k, 1 ≤ k → k < n → Subsingleton (completedCohomology p G k)) ∧
          Nonempty (completedCohomology p G n ≃+ ZMod p)
