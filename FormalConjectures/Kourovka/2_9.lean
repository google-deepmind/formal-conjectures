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
# Problem 2.9

by O. N. Golovin

Do there exist regular associative operations on the class of groups satisfying the weakened
Mal'cev condition (monomorphisms of the factors of an arbitrary product can be glued together
into a homomorphism of the whole product), but not satisfying the analogous condition for
epimorphisms of the factors?

*References:*
- [The Kourovka Notebook](https://arxiv.org/abs/1401.0300v52), Problem 2.9.
- O. N. Golovin, *Functor operations on the class of all groups*, Dokl. Akad. Nauk SSSR 149
  (1963), 12–15.
- O. N. Golovin, *Polyverbal operations*, Trudy Moskov. Mat. Obshch. 12 (1963), 413–435.
-/

@[expose] public section

namespace Kourovka.«2.9»

universe u

/-- An operation on the class of groups assigns to every indexed family of groups
$\{G_i\}_{i \in \iota}$ a product group $\prod^\circ_{i \in \iota} G_i$ together with
canonical homomorphisms $\sigma_i : G_i \to \prod^\circ_{j \in \iota} G_j$ from each factor. -/
structure GroupOperation where
  /-- The product group assigned to a family of groups. -/
  obj : ∀ {ι : Type u}, (ι → GrpCat.{u}) → GrpCat.{u}
  /-- The canonical homomorphism from the $i$-th factor into the product. -/
  embed : ∀ {ι : Type u} (G : ι → GrpCat.{u}) (i : ι), G i →* obj G

/-- Golovin's regularity axioms for a group operation:
1. Every factor homomorphism $\sigma_i : G_i \to \prod^\circ_{j \in \iota} G_j$ is injective.
2. The images of the factors generate the product group $\prod^\circ_{i \in \iota} G_i$.
3. For every $i \in \iota$, the image $\sigma_i(G_i)$ intersects the normal closure of the
   union of the remaining factor images trivially.
4. Abstractness and symmetry: the operation is invariant under bijections of index sets and
   isomorphisms of the factors. -/
structure IsRegular (op : GroupOperation.{u}) : Prop where
  /-- Each canonical factor homomorphism is injective. -/
  embed_injective : ∀ {ι : Type u} (G : ι → GrpCat.{u}) (i : ι),
    Function.Injective (op.embed G i)
  /-- The images of the factors generate the product group. -/
  iSup_range_embed : ∀ {ι : Type u} (G : ι → GrpCat.{u}),
    ⨆ i, (op.embed G i).range = ⊤
  /-- Each factor intersects the normal closure of all remaining factors trivially. -/
  inf_normalClosure_eq_bot : ∀ {ι : Type u} (G : ι → GrpCat.{u}) (i : ι),
    (op.embed G i).range ⊓
      Subgroup.normalClosure (⋃ (j : ι) (_ : j ≠ i), ((op.embed G j).range : Set (op.obj G))) = ⊥
  /-- Invariance under index reindexing and factor isomorphisms. -/
  abstract : ∀ {ι κ : Type u} (e : ι ≃ κ) (G : ι → GrpCat.{u}) (H : κ → GrpCat.{u})
    (φ : ∀ i, G i ≃* H (e i)),
    ∃ Φ : op.obj G ≃* op.obj H, ∀ i g, Φ (op.embed G i g) = op.embed H (e i) (φ i g)

/-- Generalized associativity (Golovin's associativity postulate) for a group operation:
for any nested family of groups $\{G_{j,k}\}_{j \in J, k \in K_j}$, there is a group
isomorphism $\prod^\circ_{j \in J} (\prod^\circ_{k \in K_j} G_{j,k}) \cong
\prod^\circ_{(j,k)} G_{j,k}$ compatible with the canonical factor embeddings. -/
def IsAssociative (op : GroupOperation.{u}) : Prop :=
  ∀ {J : Type u} {K : J → Type u} (G : (Σ j, K j) → GrpCat.{u}),
    ∃ α : op.obj (fun j => op.obj (fun k => G ⟨j, k⟩)) ≃* op.obj G,
      ∀ j k g, α (op.embed _ j (op.embed _ k g)) = op.embed G ⟨j, k⟩ g

/-- Full functoriality for a group operation: arbitrary homomorphisms of the factors can be
glued together into a homomorphism of the whole product. -/
def IsFunctorial (op : GroupOperation.{u}) : Prop :=
  ∀ {ι : Type u} (G H : ι → GrpCat.{u}) (f : ∀ i, G i →* H i),
    ∃ Φ : op.obj G →* op.obj H, ∀ i, Φ.comp (op.embed G i) = (op.embed H i).comp (f i)

/-- The weakened Mal'cev condition: monomorphisms (injective homomorphisms) of the factors of
an arbitrary product can be glued together into a homomorphism of the whole product. -/
def SatisfiesWeakMalcev (op : GroupOperation.{u}) : Prop :=
  ∀ {ι : Type u} (G H : ι → GrpCat.{u}) (f : ∀ i, G i →* H i),
    (∀ i, Function.Injective (f i)) →
    ∃ Φ : op.obj G →* op.obj H, ∀ i, Φ.comp (op.embed G i) = (op.embed H i).comp (f i)

/-- The epimorphism gluing condition (MacLane's postulate): epimorphisms (surjective
homomorphisms) of the factors of an arbitrary product can be glued together into a
homomorphism of the whole product. -/
def SatisfiesEpiCondition (op : GroupOperation.{u}) : Prop :=
  ∀ {ι : Type u} (G H : ι → GrpCat.{u}) (f : ∀ i, G i →* H i),
    (∀ i, Function.Surjective (f i)) →
    ∃ Φ : op.obj G →* op.obj H, ∀ i, Φ.comp (op.embed G i) = (op.embed H i).comp (f i)

/--
Do there exist regular associative operations on the class of groups satisfying the weakened
Mal'cev condition (that is, monomorphisms of the factors of an arbitrary product can be glued
together, generally speaking, into a homomorphism of the whole product), but not satisfying
the analogous condition for epimorphisms of the factors?
-/
@[category research open, question, AMS 20]
theorem kourovka_2_9 :
    ∃ op : GroupOperation.{0},
      IsRegular op ∧ IsAssociative op ∧
      SatisfiesWeakMalcev op ∧ ¬ SatisfiesEpiCondition op := by
  sorry

/- ### Basic API for regular group operations -/

/-- For a regular operation, a homomorphism out of a product is uniquely determined by its
restrictions to the factor embeddings. -/
@[category API, AMS 20]
theorem IsRegular.ext_hom {op : GroupOperation.{u}} (hop : IsRegular op)
    {ι : Type u} {G : ι → GrpCat.{u}} {K : Type*} [Group K]
    {Φ Ψ : op.obj G →* K}
    (h : ∀ i, Φ.comp (op.embed G i) = Ψ.comp (op.embed G i)) : Φ = Ψ := by
  have heq : ⊤ ≤ Φ.eqLocus Ψ := by
    rw [← hop.iSup_range_embed G]
    refine iSup_le fun i => ?_
    rintro _ ⟨g, rfl⟩
    exact DFunLike.congr_fun (h i) g
  ext x
  exact heq (Subgroup.mem_top x)

/-- For a regular operation, gluing surjective factor homomorphisms automatically produces
a surjective homomorphism of the product. -/
@[category API, AMS 20]
theorem IsRegular.surjective_of_epi_glue {op : GroupOperation.{u}} (hop : IsRegular op)
    {ι : Type u} {G H : ι → GrpCat.{u}} {f : ∀ i, G i →* H i}
    (hf : ∀ i, Function.Surjective (f i)) {Φ : op.obj G →* op.obj H}
    (hΦ : ∀ i, Φ.comp (op.embed G i) = (op.embed H i).comp (f i)) :
    Function.Surjective Φ := by
  rw [← MonoidHom.range_eq_top, eq_top_iff, ← hop.iSup_range_embed H]
  refine iSup_le fun i => ?_
  rintro _ ⟨y, rfl⟩
  obtain ⟨x, rfl⟩ := hf i y
  exact ⟨op.embed G i x, DFunLike.congr_fun (hΦ i) x⟩

/-- A group operation is fully functorial if and only if it satisfies both the weakened Mal'cev
condition (for monomorphisms) and the epimorphism gluing condition. -/
@[category API, AMS 20]
theorem isFunctorial_iff (op : GroupOperation.{u}) :
    IsFunctorial op ↔ SatisfiesWeakMalcev op ∧ SatisfiesEpiCondition op := by
  constructor
  · intro h
    exact ⟨fun G H f _ => h G H f, fun G H f _ => h G H f⟩
  · rintro ⟨hmono, hepi⟩ ι G H f
    let K : ι → GrpCat.{u} := fun i => GrpCat.of (f i).range
    let e : ∀ i, G i →* K i := fun i => (f i).rangeRestrict
    let m : ∀ i, K i →* H i := fun i => (f i).range.subtype
    obtain ⟨Φ₁, hΦ₁⟩ := hepi G K e fun i => (f i).rangeRestrict_surjective
    obtain ⟨Φ₂, hΦ₂⟩ := hmono K H m fun i => (f i).range.subtype_injective
    refine ⟨Φ₂.comp Φ₁, fun i => ?_⟩
    rw [MonoidHom.comp_assoc, hΦ₁ i, ← MonoidHom.comp_assoc, hΦ₂ i, MonoidHom.comp_assoc]
    rfl

private def grpCast {A B : GrpCat.{u}} (h : A = B) : A ≃* B :=
  h ▸ MulEquiv.refl A

/- ### Direct product (restricted direct product) -/

/-- The restricted direct product of a family of groups, defined as the subgroup of the
Cartesian product `∀ i, G i` consisting of tuples with only finitely many non-identity
coordinates. For finite index sets this equals the full Cartesian product `∀ i, G i`. -/
def restrictedDirectProduct {ι : Type u} (G : ι → GrpCat.{u}) : Subgroup (∀ i, G i) where
  carrier := {x | {i | x i ≠ 1}.Finite}
  mul_mem' {x y} hx hy := by
    refine (hx.union hy).subset fun i hi => ?_
    change x i * y i ≠ 1 at hi
    by_cases hx1 : x i = 1
    · right
      change y i ≠ 1
      intro hy1
      exact hi (by rw [hx1, hy1, mul_one])
    · exact Or.inl hx1
  one_mem' := by simp
  inv_mem' {x} hx := by simpa [inv_eq_one] using hx

/-- On a finite index type, the restricted direct product coincides with the full Cartesian
product `∀ i, G i`. -/
@[category test, AMS 20]
theorem restrictedDirectProduct_eq_top_of_finite {ι : Type u} [Finite ι] (G : ι → GrpCat.{u}) :
    restrictedDirectProduct G = ⊤ :=
  eq_top_iff.mpr fun _ _ => Set.toFinite _

/-- The direct product (restricted direct product) as a `GroupOperation`. -/
noncomputable def directProductOp : GroupOperation.{u} where
  obj G := GrpCat.of (restrictedDirectProduct G)
  embed {ι} G i :=
    letI := Classical.decEq ι
    (MonoidHom.mulSingle (fun j => (G j : Type u)) i).codRestrict
      (restrictedDirectProduct G) fun g =>
      (Set.finite_singleton i).subset fun j hj => by
        change Pi.mulSingle (M := fun k => (G k : Type u)) i g j ≠ 1 at hj
        by_contra hji
        exact hj (Pi.mulSingle_eq_of_ne (M := fun k => (G k : Type u)) hji g)

/-- Coordinate evaluation of the canonical factor embedding into the restricted direct product. -/
@[category API, AMS 20]
theorem directProductOp_embed_apply {ι : Type u} [DecidableEq ι]
    (G : ι → GrpCat.{u}) (i j : ι) (g : G i) :
    (directProductOp.embed G i g).1 j =
      Pi.mulSingle (M := fun k => (G k : Type u)) i g j := by
  change @Pi.mulSingle ι (fun k => (G k : Type u)) _ (Classical.decEq ι) i g j = _
  by_cases h : j = i
  · subst h
    simp [Pi.mulSingle_eq_same]
  · simp [h]

/-- The direct product operation satisfies all of Golovin's regularity axioms. -/
@[category API, AMS 20]
theorem directProductOp_isRegular : IsRegular directProductOp.{u} where
  embed_injective {ι} G i x y hxy := by
    classical
    have h := congrArg (fun z : restrictedDirectProduct G => z.1 i) hxy
    simpa [directProductOp_embed_apply, Pi.mulSingle_eq_same] using h
  iSup_range_embed {ι} G := by
    classical
    rw [eq_top_iff]
    rintro ⟨x, hx⟩ _
    set H : Subgroup (restrictedDirectProduct G) := ⨆ i, (directProductOp.embed G i).range
    have hmem : x ∈ H.map (restrictedDirectProduct G).subtype := by
      refine Submonoid.pi_mem_of_mulSingle_mem_aux hx.toFinset x
        (fun i hi => by
          by_contra hne
          exact hi (hx.mem_toFinset.mpr hne))
        (fun i _ => ⟨directProductOp.embed G i (x i),
          Subgroup.mem_iSup_of_mem i ⟨x i, rfl⟩,
          funext fun j => directProductOp_embed_apply G i j (x i)⟩)
    obtain ⟨y, hy, hyx⟩ := hmem
    have : y = ⟨x, hx⟩ := Subtype.ext hyx
    rwa [← this]
  inf_normalClosure_eq_bot {ι} G i := by
    classical
    let π : directProductOp.obj G →* G i :=
      (Pi.evalMonoidHom (fun j => (G j : Type u)) i).comp (restrictedDirectProduct G).subtype
    have hle : Subgroup.normalClosure
        (⋃ (j : ι) (_ : j ≠ i),
          ((directProductOp.embed G j).range : Set (directProductOp.obj G))) ≤ π.ker := by
      refine Subgroup.normalClosure_le_normal ?_
      rintro _ ⟨_, ⟨j, rfl⟩, _, ⟨hji, rfl⟩, g, rfl⟩
      show π (directProductOp.embed G j g) = 1
      change (directProductOp.embed G j g).1 i = 1
      rw [directProductOp_embed_apply, Pi.mulSingle_eq_of_ne (Ne.symm hji)]
    rw [eq_bot_iff]
    rintro x ⟨⟨g, rfl⟩, hx⟩
    have hg : g = 1 := by
      have hker : (directProductOp.embed G i g).1 i = 1 := hle hx
      rwa [directProductOp_embed_apply, Pi.mulSingle_eq_same] at hker
    rw [hg, map_one]
    exact one_mem _
  abstract {ι κ} e G H φ := by
    classical
    let ψ : ∀ k, G (e.symm k) ≃* H k := fun k =>
      (φ (e.symm k)).trans (grpCast (congrArg H (e.apply_symm_apply k)))
    have hcast_symm : ∀ {i j : ι} (hji : j = i) (h : e j = e i) (x : ∀ m, G m),
        (φ i).symm (grpCast (congrArg H h) (φ j (x j))) = x i := by
      intro i j hji h x; subst hji; simp [grpCast]
    have hcast_right : ∀ {k k' : κ} (h : k' = k) (y : ∀ m, H m),
        grpCast (congrArg H h) (y k') = y k := by
      intro k k' h y; subst h; simp [grpCast]
    have hcast_single : ∀ {i j : ι} (hji : j = i) (h : e j = e i) (g : G i),
        grpCast (congrArg H h) (φ j (Pi.mulSingle (M := fun m => (G m : Type u)) i g j)) =
          φ i g := by
      intro i j hji h g; subst hji; simp [grpCast, Pi.mulSingle_eq_same]
    let toFun (x : restrictedDirectProduct G) : restrictedDirectProduct H :=
      ⟨fun k => ψ k (x.1 (e.symm k)), by
        have hsub : {k | ψ k (x.1 (e.symm k)) ≠ 1} ⊆ e '' {i | x.1 i ≠ 1} := by
          intro k hk
          refine ⟨e.symm k, ?_, e.apply_symm_apply k⟩
          intro h1
          exact hk (by simp [h1])
        exact (x.2.image e).subset hsub⟩
    let invFun (y : restrictedDirectProduct H) : restrictedDirectProduct G :=
      ⟨fun i => (φ i).symm (y.1 (e i)), by
        have hsub : {i | (φ i).symm (y.1 (e i)) ≠ 1} ⊆ e.symm '' {k | y.1 k ≠ 1} := by
          intro i hi
          refine ⟨e i, ?_, e.symm_apply_apply i⟩
          intro h1
          exact hi (by simp [h1])
        exact (y.2.image e.symm).subset hsub⟩
    refine ⟨{
      toFun := toFun
      invFun := invFun
      left_inv := fun x => Subtype.ext (funext fun i =>
        hcast_symm (e.symm_apply_apply i) (e.apply_symm_apply (e i)) x.1)
      right_inv := fun y => Subtype.ext (funext fun k => by
        change grpCast (congrArg H (e.apply_symm_apply k))
          (φ (e.symm k) ((φ (e.symm k)).symm (y.1 (e (e.symm k))))) = y.1 k
        rw [MulEquiv.apply_symm_apply]
        exact hcast_right (e.apply_symm_apply k) y.1)
      map_mul' := fun x y => Subtype.ext (funext fun k => map_mul (ψ k) _ _)
    }, fun i g => ?_⟩
    refine Subtype.ext (funext fun k => ?_)
    change ψ k ((directProductOp.embed G i g).1 (e.symm k)) =
      (directProductOp.embed H (e i) (φ i g)).1 k
    rw [directProductOp_embed_apply, directProductOp_embed_apply]
    by_cases h : k = e i
    · subst h
      simpa [ψ, Pi.mulSingle_eq_same] using
        hcast_single (e.symm_apply_apply i) (e.apply_symm_apply (e i)) g
    · have h' : e.symm k ≠ i := fun heq => h (by rw [← heq, e.apply_symm_apply])
      simp [Pi.mulSingle_eq_of_ne h, Pi.mulSingle_eq_of_ne h']

/-- The direct product operation satisfies generalized associativity. -/
@[category API, AMS 20]
theorem directProductOp_isAssociative : IsAssociative directProductOp.{u} := by
  intro J K G
  classical
  let toFun (x : restrictedDirectProduct (fun j => GrpCat.of (restrictedDirectProduct
      (fun k => G ⟨j, k⟩)))) : restrictedDirectProduct G :=
    ⟨fun p => (x.1 p.1).1 p.2, by
      have hsub : {p : Σ j, K j | (x.1 p.1).1 p.2 ≠ 1} ⊆
          Set.sigma {j | x.1 j ≠ 1} (fun j => {k | (x.1 j).1 k ≠ 1}) := by
        rintro ⟨j, k⟩ hjk
        refine ⟨?_, hjk⟩
        intro hj
        exact hjk (by simp [hj])
      exact (x.2.sigma fun j _ => (x.1 j).2).subset hsub⟩
  let invFun (y : restrictedDirectProduct G) :
      restrictedDirectProduct (fun j => GrpCat.of (restrictedDirectProduct (fun k => G ⟨j, k⟩))) :=
    ⟨fun j => ⟨fun k => y.1 ⟨j, k⟩,
      y.2.preimage fun _ _ _ _ h => eq_of_heq (Sigma.mk.inj h).2⟩, by
      have hsub : {j | (⟨fun k => y.1 ⟨j, k⟩,
          y.2.preimage fun _ _ _ _ h => eq_of_heq (Sigma.mk.inj h).2⟩ :
          restrictedDirectProduct (fun k => G ⟨j, k⟩)) ≠ 1} ⊆
          Sigma.fst '' {p : Σ j, K j | y.1 p ≠ 1} := by
        intro j hj
        by_contra hnot
        apply hj
        refine Subtype.ext (funext fun k => ?_)
        by_contra hjk
        exact hnot ⟨⟨j, k⟩, hjk, rfl⟩
      exact (y.2.image Sigma.fst).subset hsub⟩
  refine ⟨{
    toFun := toFun
    invFun := invFun
    left_inv := fun _ => rfl
    right_inv := fun _ => rfl
    map_mul' := fun _ _ => rfl
  }, fun j k g => ?_⟩
  refine Subtype.ext (funext fun ⟨j', k'⟩ => ?_)
  change ((directProductOp.embed (fun j => directProductOp.obj (fun k => G ⟨j, k⟩)) j
    (directProductOp.embed (fun k => G ⟨j, k⟩) k g)).1 j').1 k' =
    (directProductOp.embed G ⟨j, k⟩ g).1 ⟨j', k'⟩
  rw [directProductOp_embed_apply (fun j => directProductOp.obj (fun k => G ⟨j, k⟩)) j j',
    directProductOp_embed_apply G ⟨j, k⟩ ⟨j', k'⟩]
  by_cases hj : j' = j
  · subst hj
    simp only [Pi.mulSingle_eq_same]
    rw [directProductOp_embed_apply (fun k => G ⟨j', k⟩) k k']
    by_cases hk : k' = k
    · subst hk
      simp [Pi.mulSingle_eq_same]
    · have hp : (⟨j', k'⟩ : Σ j, K j) ≠ ⟨j', k⟩ := fun h => hk (eq_of_heq (Sigma.mk.inj h).2)
      simp [Pi.mulSingle_eq_of_ne hk, Pi.mulSingle_eq_of_ne hp]
  · have hp : (⟨j', k'⟩ : Σ j, K j) ≠ ⟨j, k⟩ := fun h => hj (Sigma.mk.inj h).1
    simp [Pi.mulSingle_eq_of_ne hj, Pi.mulSingle_eq_of_ne hp]
    rfl

/-- The direct product operation is fully functorial. -/
@[category API, AMS 20]
theorem directProductOp_isFunctorial : IsFunctorial directProductOp.{u} := by
  intro ι G H f
  classical
  let Φ : restrictedDirectProduct G →* restrictedDirectProduct H :=
    { toFun := fun x => ⟨fun i => f i (x.1 i),
        x.2.subset fun i hi h1 => hi (by simp [h1])⟩
      map_one' := Subtype.ext (funext fun i => map_one (f i))
      map_mul' := fun x y => Subtype.ext (funext fun i => map_mul (f i) _ _) }
  refine ⟨Φ, fun i => ?_⟩
  ext g
  refine Subtype.ext (funext fun j => ?_)
  change f j ((directProductOp.embed G i g).1 j) = (directProductOp.embed H i (f i g)).1 j
  rw [directProductOp_embed_apply G i j, directProductOp_embed_apply H i j]
  by_cases h : j = i
  · subst h
    simp [Pi.mulSingle_eq_same]
  · simp [h]

/-- The direct product satisfies both the weakened Mal'cev condition and the epimorphism
gluing condition. -/
@[category test, AMS 20]
theorem directProductOp_satisfiesMalcev :
    SatisfiesWeakMalcev directProductOp.{u} ∧ SatisfiesEpiCondition directProductOp.{u} :=
  (isFunctorial_iff directProductOp.{u}).mp directProductOp_isFunctorial

/- ### Free product (`Monoid.CoprodI`) -/

/-- The free product `Monoid.CoprodI` as a `GroupOperation`. -/
def freeProductOp : GroupOperation.{u} where
  obj G := GrpCat.of (Monoid.CoprodI (fun i => (G i : Type u)))
  embed G i := Monoid.CoprodI.of (M := fun j => (G j : Type u)) (i := i)

/-- The free product operation satisfies all of Golovin's regularity axioms. -/
@[category API, AMS 20]
theorem freeProductOp_isRegular : IsRegular freeProductOp.{u} where
  embed_injective G i := Monoid.CoprodI.of_injective (M := fun j => (G j : Type u)) i
  iSup_range_embed G := by
    rw [eq_top_iff]
    intro x _
    change x ∈ (⨆ i, (Monoid.CoprodI.of (M := fun j => (G j : Type u)) (i := i)).range :
      Subgroup (Monoid.CoprodI (fun j => (G j : Type u))))
    refine Monoid.CoprodI.induction_on x (one_mem _)
      (fun i g => Subgroup.mem_iSup_of_mem i ⟨g, rfl⟩)
      (fun _ _ ha hb => mul_mem ha hb)
  inf_normalClosure_eq_bot {ι} G i := by
    classical
    let π : Monoid.CoprodI (fun j => (G j : Type u)) →* G i :=
      Monoid.CoprodI.lift fun j =>
        if h : j = i then h ▸ MonoidHom.id (G j) else 1
    have hle : Subgroup.normalClosure
        (⋃ (j : ι) (_ : j ≠ i),
          ((Monoid.CoprodI.of (M := fun k => (G k : Type u)) (i := j)).range :
            Set (Monoid.CoprodI (fun k => (G k : Type u))))) ≤ π.ker := by
      refine Subgroup.normalClosure_le_normal ?_
      rintro _ ⟨_, ⟨j, rfl⟩, _, ⟨hji, rfl⟩, g, rfl⟩
      simp [π, hji]
    rw [eq_bot_iff]
    rintro x ⟨⟨g, rfl⟩, hx⟩
    have hg : g = 1 := by
      have hker : π (Monoid.CoprodI.of (M := fun k => (G k : Type u)) (i := i) g) = 1 := hle hx
      simpa [π] using hker
    rw [hg, map_one]
    exact one_mem _
  abstract e G H φ := by
    have hsymm : ∀ {i j : _} (hji : j = i) (h : e j = e i) (g : G i),
        Monoid.CoprodI.of (M := fun m => (G m : Type u)) (i := j)
          ((φ j).symm (grpCast (congrArg H h.symm) (φ i g))) =
        Monoid.CoprodI.of (M := fun m => (G m : Type u)) (i := i) g := by
      intro i j hji h g; subst hji; simp [grpCast]
    have hright_cast : ∀ {k k' : _} (h : k' = k) (x : H k),
        Monoid.CoprodI.of (M := fun m => (H m : Type u)) (i := k')
          (grpCast (congrArg H h.symm) x) =
        Monoid.CoprodI.of (M := fun m => (H m : Type u)) (i := k) x := by
      intro k k' h x; subst h; simp [grpCast]
    let fwd : Monoid.CoprodI (fun i => (G i : Type u)) →*
        Monoid.CoprodI (fun k => (H k : Type u)) :=
      Monoid.CoprodI.lift fun i =>
        (Monoid.CoprodI.of (M := fun k => (H k : Type u)) (i := e i)).comp (φ i).toMonoidHom
    let bwdMap : ∀ k, H k →* Monoid.CoprodI (fun i => (G i : Type u)) := fun k =>
      (Monoid.CoprodI.of (M := fun i => (G i : Type u)) (i := e.symm k)).comp
        ((φ (e.symm k)).symm.toMonoidHom.comp
          (grpCast (congrArg H (e.apply_symm_apply k).symm)).toMonoidHom)
    let bwd : Monoid.CoprodI (fun k => (H k : Type u)) →*
        Monoid.CoprodI (fun i => (G i : Type u)) :=
      Monoid.CoprodI.lift bwdMap
    have hleft : bwd.comp fwd = MonoidHom.id _ := by
      refine Monoid.CoprodI.ext_hom _ _ fun i => ?_
      ext g
      simp only [MonoidHom.comp_apply, MonoidHom.id_apply, fwd, bwd, bwdMap,
        Monoid.CoprodI.lift_of]
      exact hsymm (e.symm_apply_apply i) (e.apply_symm_apply (e i)) g
    have hright : fwd.comp bwd = MonoidHom.id _ := by
      refine Monoid.CoprodI.ext_hom _ _ fun k => ?_
      ext h
      simp only [MonoidHom.comp_apply, MonoidHom.id_apply, fwd, bwd, bwdMap,
        Monoid.CoprodI.lift_of, MulEquiv.coe_toMonoidHom, MulEquiv.apply_symm_apply]
      exact hright_cast (e.apply_symm_apply k) h
    refine ⟨{
      toFun := fwd
      invFun := bwd
      left_inv := DFunLike.congr_fun hleft
      right_inv := DFunLike.congr_fun hright
      map_mul' := map_mul fwd
    }, fun i g => by
      change fwd (Monoid.CoprodI.of (M := fun m => (G m : Type u)) (i := i) g) =
        Monoid.CoprodI.of (M := fun m => (H m : Type u)) (i := e i) (φ i g)
      simp [fwd]⟩

/-- The free product operation satisfies generalized associativity. -/
@[category API, AMS 20]
theorem freeProductOp_isAssociative : IsAssociative freeProductOp.{u} := by
  intro J K G
  let fwd : Monoid.CoprodI (fun j => Monoid.CoprodI (fun k => (G ⟨j, k⟩ : Type u))) →*
      Monoid.CoprodI (fun p => (G p : Type u)) :=
    Monoid.CoprodI.lift fun j => Monoid.CoprodI.lift fun k =>
      Monoid.CoprodI.of (M := fun p => (G p : Type u)) (i := (⟨j, k⟩ : Σ j, K j))
  let bwd : Monoid.CoprodI (fun p => (G p : Type u)) →*
      Monoid.CoprodI (fun j => Monoid.CoprodI (fun k => (G ⟨j, k⟩ : Type u))) :=
    Monoid.CoprodI.lift fun p =>
      (Monoid.CoprodI.of (M := fun j => Monoid.CoprodI (fun k => (G ⟨j, k⟩ : Type u)))
        (i := p.1)).comp
      (Monoid.CoprodI.of (M := fun k => (G ⟨p.1, k⟩ : Type u)) (i := p.2))
  have hleft : bwd.comp fwd = MonoidHom.id _ := by
    refine Monoid.CoprodI.ext_hom _ _ fun j => ?_
    refine Monoid.CoprodI.ext_hom _ _ fun k => ?_
    ext g
    simp [fwd, bwd]
  have hright : fwd.comp bwd = MonoidHom.id _ := by
    refine Monoid.CoprodI.ext_hom _ _ fun ⟨j, k⟩ => ?_
    ext g
    simp [fwd, bwd]
  refine ⟨{
    toFun := fwd
    invFun := bwd
    left_inv := DFunLike.congr_fun hleft
    right_inv := DFunLike.congr_fun hright
    map_mul' := map_mul fwd
  }, fun j k g => by
    change fwd (Monoid.CoprodI.of
      (M := fun j' => Monoid.CoprodI (fun k' => (G ⟨j', k'⟩ : Type u))) (i := j)
      (Monoid.CoprodI.of (M := fun k' => (G ⟨j, k'⟩ : Type u)) (i := k) g)) =
      Monoid.CoprodI.of (M := fun p => (G p : Type u)) (i := ⟨j, k⟩) g
    simp [fwd]⟩

/-- The free product operation is fully functorial. -/
@[category API, AMS 20]
theorem freeProductOp_isFunctorial : IsFunctorial freeProductOp.{u} := by
  intro ι G H f
  let Φ : Monoid.CoprodI (fun i => (G i : Type u)) →* Monoid.CoprodI (fun i => (H i : Type u)) :=
    Monoid.CoprodI.lift fun i =>
      (Monoid.CoprodI.of (M := fun j => (H j : Type u)) (i := i)).comp (f i)
  refine ⟨Φ, fun i => ?_⟩
  exact Monoid.CoprodI.lift_comp_of _ i

/-- The free product satisfies both the weakened Mal'cev condition and the epimorphism
gluing condition. -/
@[category test, AMS 20]
theorem freeProductOp_satisfiesMalcev :
    SatisfiesWeakMalcev freeProductOp.{u} ∧ SatisfiesEpiCondition freeProductOp.{u} :=
  (isFunctorial_iff freeProductOp.{u}).mp freeProductOp_isFunctorial

end Kourovka.«2.9»
