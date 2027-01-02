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
theorem directProductOp_isRegular : IsRegular directProductOp.{u} := by
  sorry

/-- The direct product operation satisfies generalized associativity. -/
@[category API, AMS 20]
theorem directProductOp_isAssociative : IsAssociative directProductOp.{u} := by
  sorry

/-- The direct product operation is fully functorial. -/
@[category API, AMS 20]
theorem directProductOp_isFunctorial : IsFunctorial directProductOp.{u} := by
  intro ι G H f
  classical
  refine ⟨{ toFun := fun x => ⟨fun i => f i (x.1 i), x.2.subset fun i hi h1 => hi (by simp [h1])⟩
            map_one' := Subtype.ext (funext fun i => map_one (f i))
            map_mul' := fun x y => Subtype.ext (funext fun i => map_mul (f i) _ _) }, fun i => ?_⟩
  ext g
  refine Subtype.ext (funext fun j => ?_)
  change f j ((directProductOp.embed G i g).1 j) = (directProductOp.embed H i (f i g)).1 j
  rw [directProductOp_embed_apply G i j, directProductOp_embed_apply H i j]
  by_cases h : j = i
  · subst h; simp [Pi.mulSingle_eq_same]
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
theorem freeProductOp_isRegular : IsRegular freeProductOp.{u} := by
  sorry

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
