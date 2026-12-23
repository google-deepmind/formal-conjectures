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
# Products of free pro-$p$ groups in Poincaré duality groups of dimension $3$

Kourovka Notebook Problem 20.118 asks whether a pro-$p$ group that is a Poincaré duality group
of dimension $3$ can contain a direct product $F_2\times F_2$ of free pro-$p$ groups of rank $2$.

A pro-$p$ group is a profinite group whose continuous finite quotients are $p$-groups. The free
pro-$p$ group of rank $n$ is the pro-$p$ completion of the free group of rank $n$. Containment
means a closed subgroup that is continuously isomorphic to $F_2\times F_2$.

A pro-$p$ group $G$ is a Poincaré duality group of dimension $n$ when its continuous
cohomological dimension is $n$, each group $H^k(G,\mathbb{F}_p)$ is finite, $H^k(G,\mathbb{F}_p[[G]])$
vanishes for $1\le k\le n-1$, and $H^n(G,\mathbb{F}_p[[G]])$ is isomorphic to $\mathbb{F}_p$. The
completed group algebra $\mathbb{F}_p[[G]]$ is the inverse limit of the group algebras
$\mathbb{F}_p[G/N]$ over the open normal subgroups $N$ of $G$.

The December 2026 Kourovka Notebook lists Problem 20.118 with no solution comment. If such a
subgroup exists, then the corresponding Poincaré duality group is not coherent, so a positive
answer would answer Problem 20.117 negatively. In the abstract setting, Kropholler and Roller
proved that a Poincaré duality group of dimension $3$ cannot contain a product of two free
groups of rank $2$. A coherent pro-$p$ group cannot contain a closed copy of $F_2\times F_2$,
because that product is not coherent, but this does not decide the unrestricted question.

*References:*
- [Kou26] The Kourovka Notebook, 21st edition, 2026. arXiv:1401.0300. Problem 20.118.
- [KR89] P. H. Kropholler and M. A. Roller, *Splittings of Poincaré duality groups III*,
  J. London Math. Soc. (2) **39** (1989), 271--284.
- [CZ21] I. Castellano and P. Zalesskii, *Subgroups of pro-$p$ $\mathrm{PD}^3$-groups*,
  Monatsh. Math. **196** (2021), 1--21. arXiv:2005.00423.
-/

@[expose] public section

open CategoryTheory

namespace ProPPoincareDualityFreeProduct

/-- An open normal subgroup of a topological group. -/
structure OpenNormal (G : Type*) [Group G] [TopologicalSpace G] where
  /-- The underlying subgroup. -/
  carrier : Subgroup G
  /-- The subgroup is open. -/
  isOpen' : IsOpen (carrier : Set G)
  /-- The subgroup is normal. -/
  normal' : carrier.Normal

attribute [instance] OpenNormal.normal'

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
  ∀ N : OpenNormal G, IsPGroup p (G ⧸ N.carrier)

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
    AddSubgroup (∀ N : OpenNormal G, MonoidAlgebra (ZMod p) (G ⧸ N.carrier)) where
  carrier := {f | ∀ (N M : OpenNormal G) (h : N.carrier ≤ M.carrier),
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

noncomputable instance (N : OpenNormal G) :
    TopologicalSpace (MonoidAlgebra (ZMod p) (G ⧸ N.carrier)) := ⊥

instance (N : OpenNormal G) : DiscreteTopology (MonoidAlgebra (ZMod p) (G ⧸ N.carrier)) :=
  ⟨rfl⟩

noncomputable instance : Module (ZMod p) (CompletedGroupAlgebra p G) :=
  inferInstanceAs (Module (ZMod p) (completedSubgroup p G))

/-- Left multiplication by a group element on one finite group algebra. -/
noncomputable def leftMulQuot (g : G) (N : OpenNormal G)
    (x : MonoidAlgebra (ZMod p) (G ⧸ N.carrier)) :
    MonoidAlgebra (ZMod p) (G ⧸ N.carrier) :=
  MonoidAlgebra.single (QuotientGroup.mk g : G ⧸ N.carrier) 1 * x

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
            (MonoidAlgebra.single (QuotientGroup.mk g : G ⧸ N.carrier) (1 : ZMod p)) =
          MonoidAlgebra.single (QuotientGroup.mk g : G ⧸ M.carrier) (1 : ZMod p) := by
      simp [MonoidAlgebra.mapDomainAlgHom, quotientIncl, QuotientGroup.map_mk]
    rw [hsingle, hf]⟩

@[category API, AMS 20]
lemma leftMul_add (g : G) (f₁ f₂ : CompletedGroupAlgebra p G) :
    leftMul g (f₁ + f₂) = leftMul g f₁ + leftMul g f₂ := by
  apply Subtype.ext
  funext N
  change leftMulQuot g N ((f₁ + f₂).1 N) =
    leftMulQuot g N (f₁.1 N) + leftMulQuot g N (f₂.1 N)
  simp [leftMulQuot, mul_add]

@[category API, AMS 20]
lemma leftMul_smul (g : G) (c : ZMod p) (f : CompletedGroupAlgebra p G) :
    leftMul g (c • f) = c • leftMul g f := by
  apply Subtype.ext
  funext N
  change leftMulQuot g N ((c • f).1 N) = c • leftMulQuot g N (f.1 N)
  simp [leftMulQuot]

@[category API, AMS 20]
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

@[category API, AMS 20]
lemma leftMul_one (f : CompletedGroupAlgebra p G) : leftMul (1 : G) f = f := by
  apply Subtype.ext
  funext N
  change MonoidAlgebra.single (1 : G ⧸ N.carrier) (1 : ZMod p) * f.1 N = f.1 N
  rw [← MonoidAlgebra.one_def, one_mul]

@[category API, AMS 20]
lemma leftMul_mul (g h : G) (f : CompletedGroupAlgebra p G) :
    leftMul (g * h) f = leftMul g (leftMul h f) := by
  apply Subtype.ext
  funext N
  change MonoidAlgebra.single (QuotientGroup.mk (g * h) : G ⧸ N.carrier) (1 : ZMod p) * f.1 N =
    MonoidAlgebra.single (QuotientGroup.mk g : G ⧸ N.carrier) 1 *
      (MonoidAlgebra.single (QuotientGroup.mk h : G ⧸ N.carrier) 1 * f.1 N)
  rw [QuotientGroup.mk_mul, ← mul_assoc, MonoidAlgebra.single_mul_single, one_mul]

instance : ContinuousSMul (ZMod p) (CompletedGroupAlgebra p G) where
  continuous_smul := by
    refine Continuous.subtype_mk ?_ _
    refine continuous_pi fun N => ?_
    refine (continuous_prod_of_discrete_left (α := ZMod p)).2 fun c => ?_
    let proj : CompletedGroupAlgebra p G → MonoidAlgebra (ZMod p) (G ⧸ N.carrier) :=
      fun f => f.1 N
    have hproj : Continuous proj := (continuous_apply N).comp continuous_subtype_val
    have hsmul : Continuous fun x : MonoidAlgebra (ZMod p) (G ⧸ N.carrier) => c • x :=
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
group algebra is concentrated in degree $n$, where it is isomorphic to $\mathbb{F}_p$. -/
def IsProPPD (p n : ℕ) (G : Type) [Group G] [TopologicalSpace G] [IsTopologicalGroup G] :
    Prop :=
  ¬ Subsingleton (cohomologyFp p G n) ∧
    Subsingleton (cohomologyFp p G (n + 1)) ∧
      (∀ k ≤ n, Finite (cohomologyFp p G k)) ∧
        (∀ k, 1 ≤ k → k < n → Subsingleton (completedCohomology p G k)) ∧
          Nonempty (completedCohomology p G n ≃+ ZMod p)

/-- The trivial group is a pro-$p$ group. -/
@[category test, AMS 20]
theorem isProP_punit (p : ℕ) : IsProP p PUnit := by
  intro N x
  refine ⟨0, ?_⟩
  have : Subsingleton (PUnit ⧸ N.carrier) := ⟨fun a b => by
    induction a using Quotient.ind
    induction b using Quotient.ind
    exact Quotient.sound (by simp)⟩
  have hx : x = 1 := Subsingleton.elim _ _
  simp [hx]

/-- The free pro-$p$ group of rank $0$ is trivial. -/
@[category test, AMS 20]
theorem freeProP_zero_subsingleton (p : ℕ) : Subsingleton (FreeProP p 0) := by
  refine ⟨fun f g => Subtype.ext <| funext fun N => ?_⟩
  have huniq : ∀ x y : FreeGroup (Fin 0), x = y := fun x y => Subsingleton.elim x y
  refine Quotient.inductionOn₂ (f.1 N) (g.1 N) ?_
  intro x y
  rw [QuotientGroup.eq]
  simp [huniq x y]

/-- The identity belongs to every closed subgroup. -/
@[category test, AMS 20]
theorem one_mem_closed_subgroup {G : Type*} [Group G] [TopologicalSpace G]
    (H : Subgroup G) : (1 : G) ∈ H :=
  Subgroup.one_mem _

/-- Every element of the trivial group is the identity. -/
@[category test, AMS 20]
theorem punit_eq_one (x : PUnit) : x = 1 :=
  Subsingleton.elim _ _

/-- An open normal subgroup contains the identity. -/
@[category test, AMS 20]
theorem one_mem_openNormal {G : Type*} [Group G] [TopologicalSpace G] (N : OpenNormal G) :
    (1 : G) ∈ N.carrier :=
  Subgroup.one_mem _

/--
Can a pro-$p$ Poincaré duality group of dimension $3$ contain a closed subgroup continuously
isomorphic to $F_2\times F_2$?
-/
@[category research open, question, AMS 20]
theorem kourovka_20_118 :
    ∃ (p : ℕ) (_ : p.Prime) (G : Type) (_ : Group G) (_ : TopologicalSpace G)
      (_ : IsTopologicalGroup G) (_ : CompactSpace G) (_ : T2Space G)
      (_ : TotallyDisconnectedSpace G),
      IsProP p G ∧ IsProPPD p 3 G ∧
        ∃ H : Subgroup G, IsClosed (H : Set G) ∧
          Nonempty (H ≃ₜ* (FreeProP p 2 × FreeProP p 2)) := by
  sorry

end ProPPoincareDualityFreeProduct
