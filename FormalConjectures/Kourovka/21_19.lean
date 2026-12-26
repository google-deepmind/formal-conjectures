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
# Conjecture 21.19

by A. V. Borovik

*Reference:* [The Kourovka Notebook](https://arxiv.org/abs/1401.0300v52), Problem 21.19.

- [BN94] A. V. Borovik and A. Nesin, *Groups of Finite Morley Rank*, Oxford Logic Guides 26,
  Oxford University Press, 1994.
-/

@[expose] public section

namespace Kourovka.«21.19»

/-- A group equipped with a ranked universe of definable subsets satisfying the Borovik--Nesin
axioms for a group of finite Morley rank. -/
structure FiniteMorleyRankGroup where
  carrier : Type
  [group : Group carrier]
  /-- The collection of definable subsets of the group. -/
  definable : Set (Set carrier)
  /-- The Morley rank function on definable subsets (with $\bot$ for the empty set). -/
  rank : Set carrier → WithBot ℕ
  /-- The Morley degree function on nonempty definable subsets. -/
  degree : Set carrier → ℕ
  empty_def : ∅ ∈ definable
  univ_def : Set.univ ∈ definable
  singleton_def : ∀ x : carrier, ({x} : Set carrier) ∈ definable
  compl_def : ∀ A ∈ definable, Aᶜ ∈ definable
  union_def : ∀ A ∈ definable, ∀ B ∈ definable, A ∪ B ∈ definable
  mul_left_def : ∀ g : carrier, ∀ A ∈ definable, ((g * ·) '' A) ∈ definable
  inv_def : ∀ A ∈ definable, (Inv.inv '' A) ∈ definable
  rank_empty : rank ∅ = ⊥
  rank_eq_bot_iff : ∀ A ∈ definable, rank A = ⊥ ↔ A = ∅
  rank_mono : ∀ A ∈ definable, ∀ B ∈ definable, A ⊆ B → rank A ≤ rank B
  rank_union : ∀ A ∈ definable, ∀ B ∈ definable, rank (A ∪ B) = max (rank A) (rank B)
  rank_zero_iff : ∀ A ∈ definable, rank A = (0 : ℕ) ↔ A.Nonempty ∧ A.Finite
  rank_mul_left : ∀ g : carrier, ∀ A ∈ definable, rank ((g * ·) '' A) = rank A
  rank_inv : ∀ A ∈ definable, rank (Inv.inv '' A) = rank A
  degree_pos : ∀ A ∈ definable, A.Nonempty → 0 < degree A
  degree_bound : ∀ A ∈ definable, ∀ (k : ℕ) (P : Fin k → Set carrier),
    (∀ i, P i ∈ definable) →
    (∀ i, P i ⊆ A) →
    (∀ i, rank (P i) = rank A) →
    Pairwise (fun i j => Disjoint (P i) (P j)) →
    k ≤ degree A
  /-- Descending chain condition on definable subgroups (a consequence of finite Morley rank). -/
  dcc_subgroups : WellFounded
    (fun H K : { L : Subgroup carrier // (L : Set carrier) ∈ definable } => H.val < K.val)

attribute [instance] FiniteMorleyRankGroup.group

/-- A subgroup $H$ of a group of finite Morley rank $G$ is *definable* if its underlying set
belongs to the definable subsets of $G$. -/
def IsDefinableSubgroup (G : FiniteMorleyRankGroup) (H : Subgroup G.carrier) : Prop :=
  (H : Set G.carrier) ∈ G.definable

/-- A group of finite Morley rank is *connected* if it has no proper definable subgroup of
finite index. -/
def IsConnected (G : FiniteMorleyRankGroup) : Prop :=
  ∀ H : Subgroup G.carrier, IsDefinableSubgroup G H → H.FiniteIndex → H = ⊤

/-- A definable action of a group of finite Morley rank $M$ on $S$ by group automorphisms:
a group homomorphism $\rho : M \to \mathrm{Aut}(S)$ preserving definability and whose
orbit stabilizers and invariant definable subgroups behave definably. -/
def IsDefinableAction (M S : FiniteMorleyRankGroup) (ρ : M.carrier →* MulAut S.carrier) : Prop :=
  (∀ m : M.carrier, ∀ A ∈ S.definable, (ρ m '' A) ∈ S.definable) ∧
  (∀ s : S.carrier, ∀ A ∈ S.definable, { m : M.carrier | ρ m s ∈ A } ∈ M.definable)

/-- An action $\rho : M \to \mathrm{Aut}(S)$ is *irreducible* if $M$ does not leave invariant
any definable non-trivial proper subgroup of $S$. -/
def IsIrreducibleAction (M S : FiniteMorleyRankGroup)
    (ρ : M.carrier →* MulAut S.carrier) : Prop :=
  ∀ H : Subgroup S.carrier,
    IsDefinableSubgroup S H →
    H ≠ ⊥ →
    H ≠ ⊤ →
    ∃ (m : M.carrier) (h : S.carrier), h ∈ H ∧ ρ m h ∉ H

/-- Equivalence of an action $\rho : M \to \mathrm{Aut}(S)$ to the conjugation action of $S$
on itself. -/
def IsEquivalentToConjugation (M S : FiniteMorleyRankGroup)
    (ρ : M.carrier →* MulAut S.carrier) : Prop :=
  ∃ ψ : M.carrier ≃* S.carrier,
    ∀ (m : M.carrier) (s : S.carrier), ρ m s = ψ m * s * (ψ m)⁻¹

/--
Suppose that $S$ and $M$ are groups of finite Morley rank, $S$ is an infinite simple group
such that every proper definable subgroup of $S$ is nilpotent, and $M$ is a non-trivial
connected group acting definably, faithfully, and irreducibly on $S$. Prove that this action
is equivalent to the action of $S$ on itself by conjugation.
-/
@[category research open, AMS 3 20]
theorem kourovka_21_19
    (S M : FiniteMorleyRankGroup)
    (hS_inf : Infinite S.carrier)
    (hS_simple : IsSimpleGroup S.carrier)
    (hS_nilp : ∀ H : Subgroup S.carrier,
      IsDefinableSubgroup S H → H ≠ ⊤ → Group.IsNilpotent H)
    (hM_nontriv : Nontrivial M.carrier)
    (hM_conn : IsConnected M)
    (ρ : M.carrier →* MulAut S.carrier)
    (hdef : IsDefinableAction M S ρ)
    (hfaith : Function.Injective ρ)
    (hirred : IsIrreducibleAction M S ρ) :
    IsEquivalentToConjugation M S ρ := by
  sorry

end Kourovka.«21.19»
