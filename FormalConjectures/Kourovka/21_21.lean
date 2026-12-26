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
# Conjecture 21.21

by A. V. Borovik

*Reference:* [The Kourovka Notebook](https://arxiv.org/abs/1401.0300v52), Problem 21.21.

- [BN94] A. V. Borovik and A. Nesin, *Groups of Finite Morley Rank*, Oxford Logic Guides 26,
  Oxford University Press, 1994.
-/

@[expose] public section

namespace Kourovka.«21.21»

/-- A group equipped with a ranked universe of definable subsets satisfying the Borovik--Nesin
axioms for a group of finite Morley rank. -/
structure FiniteMorleyRankGroup where
  carrier : Type
  [group : Group carrier]
  definable : Set (Set carrier)
  rank : Set carrier → WithBot ℕ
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

/-- A linear algebraic group over an algebraically closed field $k$, viewed as a Zariski-closed
subgroup of $\mathrm{GL}_d(k)$ endowed with its induced finite Morley rank structure. -/
structure LinearAlgebraicGroup extends FiniteMorleyRankGroup where
  field : Type
  [instField : Field field]
  [instAlgClosed : IsAlgClosed field]
  dim : ℕ
  embed : carrier →* Matrix.GeneralLinearGroup (Fin dim) field
  embed_injective : Function.Injective embed
  zariski_closed : ∃ I : Set (MvPolynomial (Fin dim × Fin dim) field),
    Set.range (fun g : carrier => (embed g : Matrix (Fin dim) (Fin dim) field)) =
      { A : Matrix (Fin dim) (Fin dim) field |
          IsUnit A.det ∧ ∀ p ∈ I, MvPolynomial.eval (fun ij => A ij.1 ij.2) p = 0 }

attribute [instance] LinearAlgebraicGroup.instField LinearAlgebraicGroup.instAlgClosed

/-- A connected algebraic group $M$ is *simple* (as an algebraic group) if it is non-trivial
and has no proper non-trivial connected normal definable subgroups. -/
def IsSimpleAlgebraicGroup (M : LinearAlgebraicGroup) : Prop :=
  Nontrivial M.carrier ∧
  IsConnected M.toFiniteMorleyRankGroup ∧
  ∀ N : Subgroup M.carrier,
    N.Normal →
    IsDefinableSubgroup M.toFiniteMorleyRankGroup N →
    (∀ K : Subgroup M.carrier, K ≤ N →
      IsDefinableSubgroup M.toFiniteMorleyRankGroup K →
      (K.subgroupOf N).FiniteIndex → K = N) →
    N = ⊥ ∨ N = ⊤

/-- A definable action of a group of finite Morley rank $M$ on $S$ by group automorphisms. -/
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

/--
Prove that a simple (that is, without proper non-trivial connected normal subgroups) algebraic
group $M$ over an algebraically closed field cannot act definably, faithfully, and irreducibly
on a simple group of finite Morley rank other than $M / Z(M)$.
-/
@[category research open, AMS 3 20]
theorem kourovka_21_21
    (M : LinearAlgebraicGroup)
    (hM_simple : IsSimpleAlgebraicGroup M)
    (S : FiniteMorleyRankGroup)
    (hS_simple : IsSimpleGroup S.carrier)
    (ρ : M.carrier →* MulAut S.carrier)
    (hdef : IsDefinableAction M.toFiniteMorleyRankGroup S ρ)
    (hfaith : Function.Injective ρ)
    (hirred : IsIrreducibleAction M.toFiniteMorleyRankGroup S ρ) :
    Nonempty (S.carrier ≃* M.carrier ⧸ Subgroup.center M.carrier) := by
  sorry

end Kourovka.«21.21»
