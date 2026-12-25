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
# The Cherlin–Zilber algebraicity conjecture

The Cherlin–Zilber conjecture asserts that every infinite simple group of finite Morley rank is
isomorphic to the group of $K$-points of a simple algebraic group over an algebraically closed
field $K$.

The conjecture is known for groups of Morley rank at most $3$, and for groups of even or mixed
type. The general case remains open. Katrin Tent's ICM 2026 lecture records that the general case
is still wide open, and Karhumäki–Ramsey likewise treat the conjecture as open.

*References:*
- [Zi77] B. I. Zilber, *Groups and rings whose theory is categorical*, Fund. Math. **95** (1977),
  173–188.
- [Ch79] G. Cherlin, *Groups of small Morley rank*, Ann. Math. Logic **17** (1979), 1–28.
- [Te26] K. Tent, *From the Cherlin–Zilber conjecture via sharply 2-transitive groups to the
  Burnside problem*, 2026. [arXiv:2606.18207](https://arxiv.org/abs/2606.18207).
- [KR26] U. Karhumäki and N. Ramsey, *The Borovik–Cherlin conjecture holds in ACF*, 2026.
  [arXiv:2609.02198](https://arxiv.org/abs/2609.02198).
-/

@[expose] public section

namespace CherlinZilberConjecture

universe u v

open FirstOrder FirstOrder.Language

/-- Function symbols of the language of groups: identity, inversion, and multiplication. -/
inductive GroupFunc : ℕ → Type
  | one : GroupFunc 0
  | inv : GroupFunc 1
  | mul : GroupFunc 2
  deriving DecidableEq

/-- The first-order language of groups. -/
def Language.group : Language :=
  { Functions := GroupFunc
    Relations := fun _ => Empty }

/-- The group operations interpret the language of groups. -/
instance groupStructure (G : Type*) [Group G] : Language.group.Structure G where
  funMap := fun {n} f v =>
    match n, f with
    | 0, .one => 1
    | 1, .inv => (v 0)⁻¹
    | 2, .mul => v 0 * v 1
  RelMap := fun {_} r => Empty.elim r

/-- A subset of a structure for the language of groups is definable, with parameters from the
structure. -/
def IsDefinableSubset (M : Type*) [Language.group.Structure M] (s : Set M) : Prop :=
  (Set.univ : Set M).Definable₁ Language.group s

/-- An elementary extension of a group in the language of groups. The carrier may live in any
universe, so that sufficiently saturated extensions are included. -/
structure ElementaryExtension (G : Type u) [Group G] where
  /-- The underlying type of the extension. -/
  carrier : Type v
  /-- The interpretation of the language of groups in the extension. -/
  str : Language.group.Structure carrier
  /-- The elementary embedding of the group into the extension. -/
  emb : letI := str; G ↪ₑ[Language.group] carrier

/-- Morley rank at least α, defined by ordinal recursion inside a structure M for the language
of groups. Rank at least 0 means nonempty. Rank at least β + 1 means that the set contains
infinitely many pairwise disjoint definable subsets of rank at least β. Rank at least a limit
ordinal means rank at least every smaller ordinal. -/
noncomputable def MorleyRankGeIn (M : Type*) [Language.group.Structure M] (α : Ordinal) :
    Set M → Prop :=
  α.limitRecOn
    (fun X => IsDefinableSubset M X ∧ X.Nonempty)
    (fun _β ih X =>
      IsDefinableSubset M X ∧
        ∃ Y : ℕ → Set M,
          (∀ i, Y i ⊆ X) ∧
            (Pairwise fun i j => Disjoint (Y i) (Y j)) ∧
              ∀ i, ih (Y i))
    (fun β _hβ ih X => IsDefinableSubset M X ∧ ∀ γ, (hγ : γ < β) → ih γ hγ X)

/-- A group G has Morley rank at least α when the universe of some elementary extension of G has
rank at least α, computed inside that extension. Quantifying over elementary extensions (rather
than working in G alone) ensures that the splitting witnesses for the rank are found in
sufficiently saturated extensions, as in the usual definition of Morley rank. -/
def MorleyRankGe (G : Type u) [Group G] (α : Ordinal) : Prop :=
  ∃ E : ElementaryExtension.{u, v} G,
    letI := E.str
    MorleyRankGeIn E.carrier α (Set.univ : Set E.carrier)

/-- A group has finite Morley rank when it does not have Morley rank at least ω in any
elementary extension. -/
def HasFiniteMorleyRank (G : Type u) [Group G] : Prop :=
  ¬ MorleyRankGe.{u, v} G (Ordinal.omega0.{0})

/-- The matrix entries of an element of `GL_n(K)`. -/
def glEntry {n : ℕ} {K : Type*} [Field K] (g : GL (Fin n) K) (i j : Fin n) : K :=
  (g : Matrix (Fin n) (Fin n) K) i j

/-- A subgroup of `GL_n(K)` is Zariski closed when it is cut out by polynomial equations in the
matrix entries. -/
def IsZariskiClosedGL {n : ℕ} {K : Type*} [Field K] (H : Subgroup (GL (Fin n) K)) : Prop :=
  ∃ (ι : Type) (p : ι → MvPolynomial (Fin n × Fin n) K),
    ∀ g : GL (Fin n) K,
      g ∈ H ↔ ∀ i, MvPolynomial.eval (fun ij => glEntry g ij.1 ij.2) (p i) = 0

/-- The image of a subgroup of `H` inside `GL_n(K)`. -/
def subgroupImage {n : ℕ} {K : Type*} [Field K] {H : Subgroup (GL (Fin n) K)}
    (N : Subgroup H) : Set (GL (Fin n) K) :=
  Subtype.val '' (N : Set H)

/-- A simple algebraic subgroup of `GL_n(K)`: a Zariski-closed subgroup whose only Zariski-closed
normal subgroups are the trivial subgroup and itself. -/
def IsSimpleAlgebraicGroup {n : ℕ} {K : Type*} [Field K]
    (H : Subgroup (GL (Fin n) K)) : Prop :=
  IsZariskiClosedGL H ∧
    ∀ N : Subgroup H, N.Normal →
      (∃ (ι : Type) (p : ι → MvPolynomial (Fin n × Fin n) K),
        ∀ g : GL (Fin n) K,
          g ∈ subgroupImage N ↔
            ∀ i, MvPolynomial.eval (fun ij => glEntry g ij.1 ij.2) (p i) = 0) →
        N = ⊥ ∨ N = ⊤

/-- Every singleton is definable in the language of groups. -/
@[category test, AMS 3 20]
theorem isDefinableSubset_singleton {G : Type*} [Language.group.Structure G] (a : G) :
    IsDefinableSubset G {a} :=
  Set.Definable.mono (Set.Definable.singleton (L := Language.group) a) (Set.subset_univ _)

/-- The whole group is definable in the language of groups. -/
@[category test, AMS 3 20]
theorem isDefinableSubset_univ {G : Type*} [Language.group.Structure G] :
    IsDefinableSubset G (Set.univ : Set G) := by
  refine ⟨⊤, ?_⟩
  ext x
  simp [Formula.Realize]

/-- An elementary embedding out of a finite group is surjective: if `G = {g₁, …, gₙ}`, the sentence
`∀ x, x = g₁ ∨ ⋯ ∨ x = gₙ` holds in `G`, hence in every elementary extension of `G`. -/
@[category API, AMS 3 20]
lemma ElementaryExtension.emb_surjective_of_finite {G : Type*} [Group G] [Finite G]
    (E : ElementaryExtension G) : letI := E.str; Function.Surjective E.emb := by
  let := E.str
  classical
  have : Fintype G := Fintype.ofFinite G
  let e : G ≃ Fin (Fintype.card G) := Fintype.equivFin G
  -- The formula "x is one of the parameters a₀, …, aₙ₋₁".
  let φ : Language.group.BoundedFormula (Fin (Fintype.card G)) 1 :=
    BoundedFormula.iSup fun i => (Term.var (Sum.inr 0)).bdEqual (Term.var (Sum.inl i))
  -- In G, every element is one of the enumerated elements.
  have hG : φ.alls.Realize (fun i => e.symm i) := by
    rw [BoundedFormula.realize_alls]
    intro xs
    simp only [φ, BoundedFormula.realize_iSup, BoundedFormula.realize_bdEqual,
      Term.realize_var, Sum.elim_inr, Sum.elim_inl]
    exact ⟨e (xs 0), (e.symm_apply_apply (xs 0)).symm⟩
  have hN := (E.emb.map_formula φ.alls (fun i => e.symm i)).2 hG
  rw [BoundedFormula.realize_alls] at hN
  intro y
  have hy := hN (fun _ => y)
  simp only [φ, BoundedFormula.realize_iSup, BoundedFormula.realize_bdEqual, Term.realize_var,
    Sum.elim_inr, Sum.elim_inl] at hy
  obtain ⟨i, hi⟩ := hy
  exact ⟨e.symm i, hi.symm⟩

/-- A finite group does not have Morley rank at least 1. -/
@[category test, AMS 3 20]
theorem not_morleyRankGe_one_of_finite (G : Type*) [Group G] [Finite G] :
    ¬ MorleyRankGe G 1 := by
  rintro ⟨E, hE⟩
  let := E.str
  have : Finite E.carrier := Finite.of_surjective _ (E.emb_surjective_of_finite)
  have h' : MorleyRankGeIn E.carrier (0 + 1) (Set.univ : Set E.carrier) := by
    simpa using hE
  dsimp [MorleyRankGeIn] at h'
  rw [Ordinal.limitRecOn_add_one, Ordinal.limitRecOn_zero] at h'
  obtain ⟨_, Y, _, hdisj, hY⟩ := h'
  have hne : ∀ i, (Y i).Nonempty := fun i => (hY i).2
  choose f hf using hne
  have hinj : Function.Injective f := by
    intro i j hij
    by_contra hneij
    exact Set.disjoint_left.mp (hdisj hneij) (hf i) (hij ▸ hf j)
  exact not_finite_iff_infinite.mpr (Infinite.of_injective f hinj) inferInstance

/-- Every finite group has finite Morley rank. -/
@[category test, AMS 3 20]
theorem hasFiniteMorleyRank_of_finite (G : Type*) [Group G] [Finite G] :
    HasFiniteMorleyRank G := by
  intro hω
  obtain ⟨E, hE⟩ := hω
  let := E.str
  have hlim : Order.IsSuccLimit (Ordinal.omega0.{0}) := Ordinal.isSuccLimit_omega0
  dsimp [MorleyRankGeIn] at hE
  rw [Ordinal.limitRecOn_limit _ _ _ _ hlim] at hE
  have h1 : (1 : Ordinal) < Ordinal.omega0 := Ordinal.one_lt_omega0
  exact not_morleyRankGe_one_of_finite G ⟨E, hE.2 1 h1⟩

/-- The ambient group `GL_n(K)` is Zariski closed. -/
@[category test, AMS 3 20]
theorem isZariskiClosedGL_top {n : ℕ} {K : Type*} [Field K] :
    IsZariskiClosedGL (⊤ : Subgroup (GL (Fin n) K)) := by
  refine ⟨PEmpty, fun i => PEmpty.elim i, ?_⟩
  intro g
  simp

/--
The Cherlin–Zilber conjecture. Every infinite simple group of finite Morley rank is isomorphic to
a simple algebraic subgroup of `GL_n(K)` for some algebraically closed field `K`.
-/
@[category research open, AMS 3 20]
theorem cherlin_zilber_conjecture (G : Type) [Group G] [Infinite G] [IsSimpleGroup G]
    (h : HasFiniteMorleyRank G) :
    ∃ (K : Type) (_ : Field K) (_ : IsAlgClosed K) (n : ℕ)
      (H : Subgroup (GL (Fin n) K)),
      IsSimpleAlgebraicGroup H ∧ Nonempty (G ≃* H) := by
  sorry

end CherlinZilberConjecture
