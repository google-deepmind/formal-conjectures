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
  Burnside problem*, 2026. arXiv:2606.18207.
- [KR26] U. Karhumäki and N. Ramsey, *The Borovik–Cherlin conjecture holds in ACF*, 2026.
  arXiv:2609.02198.
-/

@[expose] public section

namespace CherlinZilberConjecture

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

/-- A subset of a group is definable in the language of groups, with parameters from the group. -/
def IsDefinableSubset (G : Type*) [Group G] (s : Set G) : Prop :=
  (Set.univ : Set G).Definable₁ Language.group s

/-- Morley rank at least `α`, defined by ordinal recursion. Rank at least `0` means nonempty.
Rank at least `β + 1` means that the set contains infinitely many pairwise disjoint definable
subsets of rank at least `β`. Rank at least a limit ordinal means rank at least every smaller
ordinal. -/
noncomputable def MorleyRankGe (G : Type*) [Group G] (α : Ordinal) : Set G → Prop :=
  α.limitRecOn
    (fun X => IsDefinableSubset G X ∧ X.Nonempty)
    (fun _β ih X =>
      IsDefinableSubset G X ∧
        ∃ Y : ℕ → Set G,
          (∀ i, Y i ⊆ X) ∧
            (Pairwise fun i j => Disjoint (Y i) (Y j)) ∧
              ∀ i, ih (Y i))
    (fun β _hβ ih X => IsDefinableSubset G X ∧ ∀ γ, (hγ : γ < β) → ih γ hγ X)

/-- A group has finite Morley rank when its universe does not have Morley rank at least `ω`. -/
noncomputable def HasFiniteMorleyRank (G : Type*) [Group G] : Prop :=
  ¬ MorleyRankGe G (Ordinal.omega0.{0}) (Set.univ : Set G)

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
theorem isDefinableSubset_singleton {G : Type*} [Group G] (a : G) :
    IsDefinableSubset G {a} :=
  Set.Definable.mono (Set.Definable.singleton (L := Language.group) a) (Set.subset_univ _)

/-- The whole group is definable in the language of groups. -/
@[category test, AMS 3 20]
theorem isDefinableSubset_univ {G : Type*} [Group G] :
    IsDefinableSubset G (Set.univ : Set G) := by
  refine ⟨⊤, ?_⟩
  ext x
  simp [Formula.Realize]

/-- A finite group does not have Morley rank at least `1`. -/
@[category test, AMS 3 20]
theorem not_morleyRankGe_one_of_finite (G : Type*) [Group G] [Finite G] :
    ¬ MorleyRankGe G 1 (Set.univ : Set G) := by
  intro h
  have h' : MorleyRankGe G (0 + 1) (Set.univ : Set G) := by
    simpa using h
  dsimp [MorleyRankGe] at h'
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
  have hlim : Order.IsSuccLimit (Ordinal.omega0.{0}) := Ordinal.isSuccLimit_omega0
  dsimp [MorleyRankGe] at hω
  rw [Ordinal.limitRecOn_limit _ _ _ _ hlim] at hω
  have h1 : (1 : Ordinal) < Ordinal.omega0 := Ordinal.one_lt_omega0
  exact not_morleyRankGe_one_of_finite G (hω.2 1 h1)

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
    (_h : HasFiniteMorleyRank G) :
    ∃ (K : Type) (_ : Field K) (_ : IsAlgClosed K) (n : ℕ)
      (H : Subgroup (GL (Fin n) K)),
      IsSimpleAlgebraicGroup H ∧ Nonempty (G ≃* H) := by
  sorry

end CherlinZilberConjecture
