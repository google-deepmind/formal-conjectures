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
# Conjecture 21.20

by A. V. Borovik

*Reference:* [The Kourovka Notebook](https://arxiv.org/abs/1401.0300v52), Problem 21.20.

- [BN94] A. V. Borovik and A. Nesin, *Groups of Finite Morley Rank*, Oxford Logic Guides 26,
  Oxford University Press, 1994.
-/


@[expose] public section

namespace Kourovka.«21.20»

/-- Tuples of length $n$ in an ambient universe $U$. -/
abbrev Tuple (U : Type) (n : ℕ) : Type := Fin n → U

/-- A ranked universe: definable sets in every arity, with a Morley rank, satisfying the
Boolean, projection and rank clauses used for groups of finite Morley rank. -/
structure RankedUniverse where
  U : Type
  /-- Definable subsets of $U^n$. Parameter-definable sets are included. -/
  definable : (n : ℕ) → Set (Set (Tuple U n))
  /-- Morley rank. The value on the empty set is not constrained. -/
  rank : (n : ℕ) → Set (Tuple U n) → ℕ
  empty_def : ∀ n, (∅ : Set (Tuple U n)) ∈ definable n
  univ_def : ∀ n, (Set.univ : Set (Tuple U n)) ∈ definable n
  compl_def : ∀ n, ∀ A ∈ definable n, Aᶜ ∈ definable n
  union_def : ∀ n, ∀ A ∈ definable n, ∀ B ∈ definable n, A ∪ B ∈ definable n
  /-- Coordinate diagonals are definable. -/
  diag_def : ∀ n (i j : Fin n), {t : Tuple U n | t i = t j} ∈ definable n
  /-- Projections of definable sets are definable. -/
  proj_def : ∀ n, ∀ A ∈ definable (n + 1),
    {t : Tuple U n | ∃ x : U, Fin.snoc t x ∈ A} ∈ definable n
  /-- Reindexing coordinates preserves definability. -/
  reindex_def : ∀ m n (f : Fin m → Fin n), ∀ A ∈ definable m,
    {t : Tuple U n | (fun i => t (f i)) ∈ A} ∈ definable n
  rank_mono : ∀ n, ∀ A ∈ definable n, ∀ B ∈ definable n, A ⊆ B → rank n A ≤ rank n B
  rank_union : ∀ n, ∀ A ∈ definable n, ∀ B ∈ definable n,
    rank n (A ∪ B) = max (rank n A) (rank n B)
  rank_zero_iff : ∀ n, ∀ A ∈ definable n, rank n A = 0 ↔ A.Nonempty ∧ A.Finite
  /-- Monotonicity for nonempty definable sets: the rank is at least $k+1$ exactly when
  there are infinitely many pairwise disjoint nonempty definable subsets of rank at least
  $k$. Empty pieces are excluded, so the empty set cannot witness a contradictory bound. -/
  rank_mono_succ : ∀ n, ∀ A ∈ definable n, A.Nonempty → ∀ k : ℕ,
    k + 1 ≤ rank n A ↔
      ∃ P : ℕ → Set (Tuple U n),
        (∀ i, P i ∈ definable n ∧ (P i).Nonempty ∧ P i ⊆ A ∧ k ≤ rank n (P i)) ∧
        Pairwise (fun i j => Disjoint (P i) (P j))

/-- A group interpreted in a ranked universe: its underlying set and the graphs of
multiplication and inversion are definable. -/
structure InterpretedGroup (R : RankedUniverse) where
  carrier : Type
  [group : Group carrier]
  emb : carrier → R.U
  emb_injective : Function.Injective emb
  carrier_def : {t : Tuple R.U 1 | ∃ g : carrier, emb g = t 0} ∈ R.definable 1
  mul_def :
    {t : Tuple R.U 3 | ∃ a b : carrier, emb a = t 0 ∧ emb b = t 1 ∧ emb (a * b) = t 2} ∈
      R.definable 3
  inv_def :
    {t : Tuple R.U 2 | ∃ a : carrier, emb a = t 0 ∧ emb a⁻¹ = t 1} ∈ R.definable 2

attribute [instance] InterpretedGroup.group

/-- Image of a subset of an interpreted group in the ambient universe. -/
def imageOf {R : RankedUniverse} (G : InterpretedGroup R) (A : Set G.carrier) : Set R.U :=
  G.emb '' A

/-- A subset of an interpreted group is definable if its image is a definable unary set. -/
def IsDefinableSet {R : RankedUniverse} (G : InterpretedGroup R) (A : Set G.carrier) : Prop :=
  {t : Tuple R.U 1 | t 0 ∈ imageOf G A} ∈ R.definable 1

/-- A subgroup is definable when its underlying set is definable in the ambient universe. -/
def IsDefinableSubgroup {R : RankedUniverse} (G : InterpretedGroup R)
    (H : Subgroup G.carrier) : Prop :=
  IsDefinableSet G (H : Set G.carrier)

/-- Connected: no proper definable subgroup of finite index. -/
def IsConnected {R : RankedUniverse} (G : InterpretedGroup R) : Prop :=
  ∀ H : Subgroup G.carrier, IsDefinableSubgroup G H → H.FiniteIndex → H = ⊤

/-- The graph of an action of $M$ on $S$, as a set of triples in the common universe. -/
def actionGraph {R : RankedUniverse} (M S : InterpretedGroup R)
    (ρ : M.carrier →* MulAut S.carrier) : Set (Tuple R.U 3) :=
  {t | ∃ m : M.carrier, ∃ s : S.carrier,
      M.emb m = t 0 ∧ S.emb s = t 1 ∧ S.emb (ρ m s) = t 2}

/-- A definable action: the joint graph of $(m, s, 
ho_m(s))$ is definable in the common
ranked universe. -/
def IsDefinableAction {R : RankedUniverse} (M S : InterpretedGroup R)
    (ρ : M.carrier →* MulAut S.carrier) : Prop :=
  actionGraph M S ρ ∈ R.definable 3

/-- Irreducible: no invariant definable proper nontrivial subgroup. -/
def IsIrreducibleAction {R : RankedUniverse} (M S : InterpretedGroup R)
    (ρ : M.carrier →* MulAut S.carrier) : Prop :=
  ∀ H : Subgroup S.carrier,
    IsDefinableSubgroup S H →
    H ≠ ⊥ →
    H ≠ ⊤ →
    ∃ (m : M.carrier) (h : S.carrier), h ∈ H ∧ ρ m h ∉ H

/-- The action is equivalent to the conjugation action of $S$ on itself. -/
def IsEquivalentToConjugation {R : RankedUniverse} (M S : InterpretedGroup R)
    (ρ : M.carrier →* MulAut S.carrier) : Prop :=
  ∃ ψ : M.carrier ≃* S.carrier,
    ∀ (m : M.carrier) (s : S.carrier), ρ m s = ψ m * s * (ψ m)⁻¹


/-- A group has *no involutions* if it contains no element of order $2$. -/
def HasNoInvolutions (G : Type) [Group G] : Prop :=
  ∀ g : G, g * g = 1 → g = 1

/--
Prove that a simple group of finite Morley rank without involutions cannot act definably,
faithfully, and irreducibly on a connected group of finite Morley rank other than on itself
acting by conjugation.

Both groups are interpreted in one ranked universe, and the action is definable when its
joint graph is a definable set of triples in that universe.
-/
@[category research open, AMS 3 20]
theorem kourovka_21_20
    (R : RankedUniverse)
    (M S : InterpretedGroup R)
    (hM_simple : IsSimpleGroup M.carrier)
    (hM_no_inv : HasNoInvolutions M.carrier)
    (hS_conn : IsConnected S)
    (ρ : M.carrier →* MulAut S.carrier)
    (hdef : IsDefinableAction M S ρ)
    (hfaith : Function.Injective ρ)
    (hirred : IsIrreducibleAction M S ρ) :
    IsEquivalentToConjugation M S ρ := by
  sorry

end Kourovka.«21.20»
