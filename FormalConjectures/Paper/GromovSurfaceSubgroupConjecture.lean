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
# Gromov's surface subgroup conjecture

Gromov asked whether every one-ended word-hyperbolic group contains a closed hyperbolic surface
subgroup. Bestvina records the question as Q 1.6. A closed orientable surface of genus $g \ge 2$
has fundamental group
$$\pi_1(\Sigma_g) = \bigl\langle a_1,b_1,\dots,a_g,b_g \bigm| \prod_{i=1}^g [a_i,b_i] = 1\bigr\rangle.$$
Every closed non-orientable surface of negative Euler characteristic has an index-$2$ closed
orientable double cover of genus at least $2$. Thus it is equivalent to ask for a subgroup
isomorphic to the fundamental group of any closed hyperbolic surface.

Kahn and Markovic proved the three-manifold case in 2012: the fundamental group of a closed
hyperbolic $3$-manifold contains a surface subgroup. The conjecture remains open for arbitrary
one-ended hyperbolic groups.

Hyperbolicity and the number of ends are defined from a finite symmetric generating set. For a
finitely generated group these properties do not depend on the choice of that set.

*References:*
- [Gr87] M. Gromov, *Hyperbolic groups*, Essays in group theory, MSRI Publ. 8 (1987), 75–263.
- [Be04] M. Bestvina, *Questions in geometric group theory*, updated July 2004, Q 1.6,
  [pdf](https://www.math.utah.edu/~bestvina/eprints/questions-updated.pdf).
- [KM12] J. Kahn and V. Markovic, *Immersing almost geodesic surfaces in a closed hyperbolic
  three manifold*, Ann. of Math. 175 (2012), 1127–1190.
-/

@[expose] public section

open Set Multiplicative

namespace GromovSurfaceSubgroup

/-- The commutator $[a_i,b_i]$ in the free group on the standard generators of $\pi_1(\Sigma_g)$. -/
def surfaceCommutator (g : ℕ) (i : Fin g) : FreeGroup (Fin g ⊕ Fin g) :=
  FreeGroup.of (Sum.inl i) * FreeGroup.of (Sum.inr i) *
    (FreeGroup.of (Sum.inl i))⁻¹ * (FreeGroup.of (Sum.inr i))⁻¹

/-- The surface relator $\prod_{i=1}^g [a_i,b_i]$. -/
def surfaceRelator (g : ℕ) : FreeGroup (Fin g ⊕ Fin g) :=
  ((List.finRange g).map (surfaceCommutator g)).prod

/-- The closed orientable surface group of genus $g$. -/
abbrev SurfaceGroup (g : ℕ) := PresentedGroup ({surfaceRelator g} : Set (FreeGroup (Fin g ⊕ Fin g)))

/-- The undirected Cayley graph of $G$ with respect to $S$. -/
def cayleyGraph (G : Type*) [Group G] (S : Set G) : SimpleGraph G :=
  SimpleGraph.fromRel fun x y => x⁻¹ * y ∈ S

/-- Gromov hyperbolicity of the Cayley graph, via the four-point inequality. -/
def IsGromovHyperbolic (G : Type*) [Group G] (S : Set G) : Prop :=
  ∃ δ : ℕ, ∀ x y z w : G,
    (cayleyGraph G S).dist x y + (cayleyGraph G S).dist z w ≤
      max ((cayleyGraph G S).dist x z + (cayleyGraph G S).dist y w)
        ((cayleyGraph G S).dist x w + (cayleyGraph G S).dist y z) + 2 * δ

/-- A group is one-ended if it is infinite and deleting any finite set of vertices leaves at most
one infinite connected component in the Cayley graph. -/
def IsOneEnded (G : Type*) [Group G] (S : Set G) : Prop :=
  Infinite G ∧ ∀ F : Set G, F.Finite →
    { c : ((cayleyGraph G S).induce Fᶜ).ConnectedComponent | Infinite c.supp }.Subsingleton

/-- The standard symmetric generating set $\{\pm 1\}$ of $\mathbb{Z}$, written multiplicatively. -/
def intGeneratingSet : Set (Multiplicative ℤ) :=
  {Multiplicative.ofAdd 1, Multiplicative.ofAdd (-1)}

@[category API, AMS 20]
lemma cayleyGraph_adj {G : Type*} [Group G] {S : Set G} (hsymm : ∀ s ∈ S, s⁻¹ ∈ S)
    (h1 : (1 : G) ∉ S) {x y : G} :
    (cayleyGraph G S).Adj x y ↔ x⁻¹ * y ∈ S := by
  constructor
  · intro h
    have h' := (SimpleGraph.fromRel_adj _ _ _).1 h
    rcases h'.2 with hxy | hyx
    · exact hxy
    · have hinv : (y⁻¹ * x)⁻¹ ∈ S := hsymm _ hyx
      simpa [mul_inv_rev] using hinv
  · intro h
    refine (SimpleGraph.fromRel_adj _ _ _).2 ⟨?_, Or.inl h⟩
    intro hxy
    subst hxy
    exact h1 (by simpa using h)

@[category API, AMS 20]
lemma cayleyGraph_adj_mul_left {G : Type*} [Group G] {S : Set G} (a x y : G) :
    (cayleyGraph G S).Adj x y → (cayleyGraph G S).Adj (a * x) (a * y) := by
  intro h
  have h' := (SimpleGraph.fromRel_adj _ _ _).1 h
  refine (SimpleGraph.fromRel_adj _ _ _).2 ⟨?_, ?_⟩
  · intro heq
    exact h'.1 (mul_left_cancel heq)
  · simpa [mul_inv_rev, mul_assoc] using h'.2

@[category API, AMS 20]
def leftMulHom {G : Type*} [Group G] (S : Set G) (a : G) :
    cayleyGraph G S →g cayleyGraph G S where
  toFun x := a * x
  map_rel' := cayleyGraph_adj_mul_left a _ _

@[category API, AMS 20]
lemma reachable_one {G : Type*} [Group G] {S : Set G} (h1 : (1 : G) ∉ S)
    (hgen : Subgroup.closure S = ⊤) (g : G) :
    (cayleyGraph G S).Reachable 1 g := by
  have hg : g ∈ Subgroup.closure S := by simp [hgen]
  refine Subgroup.closure_induction (p := fun x _ => (cayleyGraph G S).Reachable 1 x)
    ?_ ?_ ?_ ?_ hg
  · intro x hx
    have hx1 : x ≠ 1 := fun h => h1 (h ▸ hx)
    exact SimpleGraph.Adj.reachable <|
      (SimpleGraph.fromRel_adj _ _ _).2 ⟨hx1.symm, Or.inl (by simpa using hx)⟩
  · exact SimpleGraph.Reachable.refl _
  · intro x y _ _ hx hy
    have hy' : (cayleyGraph G S).Reachable (x * 1) (x * y) :=
      hy.map (leftMulHom S x)
    exact hx.trans (by simpa using hy')
  · intro x _ hx
    have hx' : (cayleyGraph G S).Reachable (x⁻¹ * 1) (x⁻¹ * x) :=
      hx.map (leftMulHom S x⁻¹)
    exact (by simpa using hx' : (cayleyGraph G S).Reachable x⁻¹ 1).symm

@[category API, AMS 20]
lemma surfaceRelator_eq_one (g : ℕ) :
    PresentedGroup.mk ({surfaceRelator g} : Set (FreeGroup (Fin g ⊕ Fin g)))
      (surfaceRelator g) = 1 :=
  PresentedGroup.one_of_mem (Set.mem_singleton _)

@[category API, AMS 20]
lemma surfaceGroup_prod_eq_mk (g : ℕ) :
    ((List.finRange g).map fun i =>
        PresentedGroup.of (rels := ({surfaceRelator g} : Set (FreeGroup (Fin g ⊕ Fin g))))
            (Sum.inl i) *
          PresentedGroup.of (Sum.inr i) *
          (PresentedGroup.of (Sum.inl i))⁻¹ *
          (PresentedGroup.of (Sum.inr i))⁻¹).prod =
      PresentedGroup.mk ({surfaceRelator g} : Set (FreeGroup (Fin g ⊕ Fin g)))
        (surfaceRelator g) := by
  let rels : Set (FreeGroup (Fin g ⊕ Fin g)) := {surfaceRelator g}
  let mk := PresentedGroup.mk rels
  have hmap :
      ((List.finRange g).map fun i =>
          PresentedGroup.of (rels := rels) (Sum.inl i) *
            PresentedGroup.of (Sum.inr i) *
            (PresentedGroup.of (Sum.inl i))⁻¹ *
            (PresentedGroup.of (Sum.inr i))⁻¹) =
        ((List.finRange g).map (surfaceCommutator g)).map mk := by
    simp [List.map_map, surfaceCommutator, PresentedGroup.of, mk, map_mul, map_inv]
  rw [hmap, List.prod_hom]
  rfl

@[category API, AMS 20]
lemma intGeneratingSet_finite : intGeneratingSet.Finite :=
  (Set.finite_singleton _).insert _

@[category API, AMS 20]
lemma one_not_mem_intGeneratingSet : (1 : Multiplicative ℤ) ∉ intGeneratingSet := by
  intro h
  simp only [intGeneratingSet, Set.mem_insert_iff, Set.mem_singleton_iff] at h
  rcases h with h | h
  · have := congrArg toAdd h
    simp at this
  · have := congrArg toAdd h
    simp at this

@[category API, AMS 20]
lemma intGeneratingSet_symm : ∀ s ∈ intGeneratingSet, s⁻¹ ∈ intGeneratingSet := by
  intro s hs
  simp only [intGeneratingSet, Set.mem_insert_iff, Set.mem_singleton_iff] at hs ⊢
  rcases hs with hs | hs <;> subst hs <;> simp [← ofAdd_neg]

@[category API, AMS 20]
lemma intGeneratingSet_generates : Subgroup.closure intGeneratingSet = ⊤ := by
  rw [Subgroup.eq_top_iff']
  intro x
  have hx : x = Multiplicative.ofAdd (Multiplicative.toAdd x) := rfl
  rw [hx]
  refine Int.induction_on (motive := fun n => Multiplicative.ofAdd n ∈ Subgroup.closure intGeneratingSet)
    (Multiplicative.toAdd x) ?_ ?_ ?_
  · simp
  · intro n ih
    have hgen : Multiplicative.ofAdd 1 ∈ Subgroup.closure intGeneratingSet :=
      Subgroup.subset_closure (by simp [intGeneratingSet])
    simpa [ofAdd_add] using mul_mem ih hgen
  · intro n ih
    have hgen : Multiplicative.ofAdd (-1) ∈ Subgroup.closure intGeneratingSet :=
      Subgroup.subset_closure (by simp [intGeneratingSet])
    simpa [ofAdd_add, sub_eq_add_neg] using mul_mem ih hgen

@[category API, AMS 20]
lemma int_adj_toAdd {x y : Multiplicative ℤ}
    (h : (cayleyGraph (Multiplicative ℤ) intGeneratingSet).Adj x y) :
    Multiplicative.toAdd y = Multiplicative.toAdd x + 1 ∨
      Multiplicative.toAdd y = Multiplicative.toAdd x - 1 := by
  have hmem : x⁻¹ * y ∈ intGeneratingSet :=
    (cayleyGraph_adj intGeneratingSet_symm one_not_mem_intGeneratingSet).1 h
  simp only [intGeneratingSet, Set.mem_insert_iff, Set.mem_singleton_iff] at hmem
  rcases hmem with hmem | hmem
  · left
    have := congrArg Multiplicative.toAdd hmem
    simp [toAdd_mul, toAdd_inv] at this
    omega
  · right
    have := congrArg Multiplicative.toAdd hmem
    simp [toAdd_mul, toAdd_inv] at this
    omega

@[category API, AMS 20]
lemma int_same_sign_of_adj {x y : Multiplicative ℤ}
    (hx : x ≠ 1) (hy : y ≠ 1)
    (h : (cayleyGraph (Multiplicative ℤ) intGeneratingSet).Adj x y) :
    (0 < Multiplicative.toAdd x ↔ 0 < Multiplicative.toAdd y) := by
  have hx0 : Multiplicative.toAdd x ≠ 0 := fun h0 => hx (Multiplicative.toAdd.injective h0)
  have hy0 : Multiplicative.toAdd y ≠ 0 := fun h0 => hy (Multiplicative.toAdd.injective h0)
  rcases int_adj_toAdd h with hxy | hxy <;> omega

@[category API, AMS 20]
lemma int_walk_same_sign {u v : {z : Multiplicative ℤ // z ∈ ({1} : Set (Multiplicative ℤ))ᶜ}}
    (p : ((cayleyGraph (Multiplicative ℤ) intGeneratingSet).induce
      ({1} : Set (Multiplicative ℤ))ᶜ).Walk u v) :
    (0 < Multiplicative.toAdd u.1 ↔ 0 < Multiplicative.toAdd v.1) := by
  induction p with
  | nil => rfl
  | @cons u v _ hadj _ ih =>
    have hu : u.1 ≠ 1 := (Set.mem_compl_iff _ _).1 u.property
    have hv : v.1 ≠ 1 := (Set.mem_compl_iff _ _).1 v.property
    exact (int_same_sign_of_adj hu hv hadj).trans ih

@[category API, AMS 20]
lemma int_same_sign_of_reachable
    {x y : {z : Multiplicative ℤ // z ∈ ({1} : Set (Multiplicative ℤ))ᶜ}}
    (h : ((cayleyGraph (Multiplicative ℤ) intGeneratingSet).induce
      ({1} : Set (Multiplicative ℤ))ᶜ).Reachable x y) :
    (0 < Multiplicative.toAdd x.1 ↔ 0 < Multiplicative.toAdd y.1) :=
  h.elim int_walk_same_sign

/-- The Cayley graph of a generating set is connected. -/
@[category test, AMS 20]
theorem cayleyGraph_connected {G : Type*} [Group G] {S : Set G} (h1 : (1 : G) ∉ S)
    (hgen : Subgroup.closure S = ⊤) :
    (cayleyGraph G S).Connected := by
  refine SimpleGraph.connected_iff _ |>.2 ⟨?_, ⟨1⟩⟩
  intro x y
  have hx := reachable_one h1 hgen x
  have hy := reachable_one h1 hgen y
  have hx' : (cayleyGraph G S).Reachable (x * 1) (x * x⁻¹) :=
    (reachable_one h1 hgen x⁻¹).map (leftMulHom S x)
  exact (by simpa using hx' : (cayleyGraph G S).Reachable x 1).trans hy

/-- For $g \ge 2$, the surface group embeds into itself by the identity homomorphism. -/
@[category test, AMS 20]
theorem surfaceGroup_contains_self (g : ℕ) (_hg : 2 ≤ g) :
    Function.Injective (MonoidHom.id (SurfaceGroup g)) :=
  fun _ _ h => h

/-- In the surface group, the product of the standard commutators is the identity. -/
@[category test, AMS 20]
theorem surfaceGroup_relator_eq_one (g : ℕ) :
    ((List.finRange g).map fun i =>
        PresentedGroup.of (rels := ({surfaceRelator g} : Set (FreeGroup (Fin g ⊕ Fin g))))
            (Sum.inl i) *
          PresentedGroup.of (Sum.inr i) *
          (PresentedGroup.of (Sum.inl i))⁻¹ *
          (PresentedGroup.of (Sum.inr i))⁻¹).prod = 1 := by
  rw [surfaceGroup_prod_eq_mk, surfaceRelator_eq_one]

/-- Every finite group is Gromov-hyperbolic with respect to a finite generating set. -/
@[category test, AMS 20]
theorem isGromovHyperbolic_finite {G : Type*} [Group G] [Fintype G] {S : Set G}
    (_h1 : (1 : G) ∉ S) (_hgen : Subgroup.closure S = ⊤) :
    IsGromovHyperbolic G S := by
  let d := fun x y : G => (cayleyGraph G S).dist x y
  let δ := Finset.univ.sup fun x : G => Finset.univ.sup fun y : G => d x y
  have hd : ∀ x y, d x y ≤ δ := by
    intro x y
    exact (Finset.le_sup (f := fun y : G => d x y) (Finset.mem_univ y)).trans
      (Finset.le_sup (f := fun x : G => Finset.univ.sup fun y : G => d x y) (Finset.mem_univ x))
  refine ⟨δ, ?_⟩
  intro x y z w
  have hxy := hd x y
  have hzw := hd z w
  have hxz := hd x z
  have hyw := hd y w
  have hxw := hd x w
  have hyz := hd y z
  dsimp [d] at hxy hzw hxz hyw hxw hyz ⊢
  omega

/-- The infinite cyclic group is not one-ended: deleting the identity leaves two infinite rays. -/
@[category test, AMS 20]
theorem not_isOneEnded_int :
    ¬ IsOneEnded (Multiplicative ℤ) intGeneratingSet := by
  intro h
  let Γ := cayleyGraph (Multiplicative ℤ) intGeneratingSet
  let F : Set (Multiplicative ℤ) := {1}
  have hF : F.Finite := Set.finite_singleton _
  have hpos : ofAdd (1 : ℤ) ≠ 1 := by
    intro h
    have := congrArg toAdd h
    simp at this
  have hneg : ofAdd (-1 : ℤ) ≠ 1 := by
    intro h
    have := congrArg toAdd h
    simp at this
  let ΓF := Γ.induce Fᶜ
  let cpos := ΓF.connectedComponentMk ⟨ofAdd 1, by simp [F]⟩
  let cneg := ΓF.connectedComponentMk ⟨ofAdd (-1), by simp [F]⟩
  have hinf_pos : Infinite cpos.supp := by
    let f : ℕ → ↑(Fᶜ) := fun n =>
      ⟨ofAdd (n + 1), by
        intro hmem
        have heq : ofAdd (n + 1 : ℤ) = 1 := by simpa [F] using hmem
        have := congrArg toAdd heq
        simp at this
        omega⟩
    have hf : Function.Injective f := by
      intro a b hab
      have := congrArg (fun z : ↑(Fᶜ) => toAdd z.1) hab
      simp [f] at this
      omega
    have hmem : ∀ n, f n ∈ cpos.supp := by
      intro n
      induction n with
      | zero =>
        change ΓF.connectedComponentMk (f 0) = cpos
        simp [cpos, f]
      | succ n ih =>
        have hadj : Γ.Adj (ofAdd (n + 1 : ℤ)) (ofAdd (n + 2 : ℤ)) := by
          refine (cayleyGraph_adj intGeneratingSet_symm one_not_mem_intGeneratingSet).2 ?_
          have hmul : (ofAdd (n + 1 : ℤ))⁻¹ * ofAdd (n + 2 : ℤ) = ofAdd 1 := by
            apply toAdd.injective
            simp [toAdd_mul, toAdd_inv]
          rw [hmul]
          simp [intGeneratingSet]
        have hreach : ΓF.Reachable (f n) (f (n + 1)) :=
          SimpleGraph.Adj.reachable (show ΓF.Adj (f n) (f (n + 1)) from hadj)
        have heq := (SimpleGraph.ConnectedComponent.eq).2 hreach
        simp only [SimpleGraph.ConnectedComponent.supp, Set.mem_ofPred_eq] at ih ⊢
        exact heq.symm.trans ih
    have hinj : Function.Injective fun n => (⟨f n, hmem n⟩ : cpos.supp) := by
      intro a b hab
      exact hf (Subtype.ext_iff.1 hab)
    exact Infinite.of_injective _ hinj
  have hinf_neg : Infinite cneg.supp := by
    let f : ℕ → ↑(Fᶜ) := fun n =>
      ⟨ofAdd (-(n + 1 : ℤ)), by
        intro hmem
        have heq : ofAdd (-(n + 1 : ℤ)) = 1 := by simpa [F] using hmem
        have := congrArg toAdd heq
        simp at this
        omega⟩
    have hf : Function.Injective f := by
      intro a b hab
      have := congrArg (fun z : ↑(Fᶜ) => toAdd z.1) hab
      simp [f] at this
      omega
    have hmem : ∀ n, f n ∈ cneg.supp := by
      intro n
      induction n with
      | zero =>
        change ΓF.connectedComponentMk (f 0) = cneg
        simp [cneg, f]
      | succ n ih =>
        have hadj : Γ.Adj (ofAdd (-(n + 1 : ℤ))) (ofAdd (-(n + 2 : ℤ))) := by
          refine (cayleyGraph_adj intGeneratingSet_symm one_not_mem_intGeneratingSet).2 ?_
          have hmul : (ofAdd (-(n + 1 : ℤ)))⁻¹ * ofAdd (-(n + 2 : ℤ)) = ofAdd (-1) := by
            apply toAdd.injective
            simp [toAdd_mul, toAdd_inv]
            omega
          rw [hmul]
          simp [intGeneratingSet]
        have hreach : ΓF.Reachable (f n) (f (n + 1)) :=
          SimpleGraph.Adj.reachable (show ΓF.Adj (f n) (f (n + 1)) from hadj)
        have heq := (SimpleGraph.ConnectedComponent.eq).2 hreach
        simp only [SimpleGraph.ConnectedComponent.supp, Set.mem_ofPred_eq] at ih ⊢
        exact heq.symm.trans ih
    have hinj : Function.Injective fun n => (⟨f n, hmem n⟩ : cneg.supp) := by
      intro a b hab
      exact hf (Subtype.ext_iff.1 hab)
    exact Infinite.of_injective _ hinj
  have hne : cpos ≠ cneg := by
    intro heq
    have hreach : ΓF.Reachable ⟨ofAdd 1, by simp [F]⟩ ⟨ofAdd (-1), by simp [F]⟩ :=
      (SimpleGraph.ConnectedComponent.eq).1 heq
    have hsign := int_same_sign_of_reachable hreach
    simp at hsign
  have hsub := h.2 F hF
  exact hne (hsub hinf_pos hinf_neg)

/-- **Gromov's surface subgroup conjecture.** Every finitely generated one-ended Gromov-hyperbolic
group contains a subgroup isomorphic to $\pi_1(\Sigma_g)$ for some $g \ge 2$. -/
@[category research open, AMS 20]
theorem gromov_surface_subgroup_conjecture :
    ∀ (G : Type) [Group G] (S : Set G),
      S.Finite →
      (1 : G) ∉ S →
      (∀ s ∈ S, s⁻¹ ∈ S) →
      Subgroup.closure S = ⊤ →
      IsOneEnded G S →
      IsGromovHyperbolic G S →
      ∃ (g : ℕ) (_hg : 2 ≤ g) (φ : SurfaceGroup g →* G), Function.Injective φ := by
  sorry

end GromovSurfaceSubgroup
