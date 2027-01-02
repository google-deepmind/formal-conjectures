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
# Problem 20.11

by G. M. Bergman

*Reference:* [The Kourovka Notebook](https://arxiv.org/abs/1401.0300v52), Problem 20.11.
-/

@[expose] public section

namespace Kourovka.«20.11»

/--
A subgroup $G$ of a group has *rank* $r$ if it is free of rank $r$, i.e. it is finitely generated
of rank $r$ and isomorphic to a free group. For free groups the minimal number of generators
equals the rank.
-/
def HasRank {H : Type*} [Group H] (G : Subgroup H) (r : ℕ) : Prop :=
  IsFreeGroup G ∧ ∃ h : Group.FG G, @Group.rank G _ h = r

/--
The subgroups of rank $r$ lying between $F$ and $H'$, where $r$ is the least rank of a
finite-rank free subgroup between $F$ and $H'$.
-/
def IsMinimalRankBetween {A : Type*} [Group A] (F H' G : Subgroup A) (r : ℕ) : Prop :=
  F ≤ G ∧ G ≤ H' ∧ HasRank G r

/--
Let $F \leqslant H$ be free groups such that some free group of finite rank lies between them,
and let $r$ be the least rank of such a group. The four statements below ask which of the
properties (i), (i$'$), (ii), (ii$'$) must hold.
-/
structure Setup {A : Type*} [Group A] (F H' : Subgroup A) (r : ℕ) : Prop where
  freeF : IsFreeGroup F
  freeH : IsFreeGroup H'
  le : F ≤ H'
  exists_finite_rank : ∃ G : Subgroup A, F ≤ G ∧ G ≤ H' ∧ ∃ s, HasRank G s
  least : IsLeast {s : ℕ | ∃ G : Subgroup A, F ≤ G ∧ G ≤ H' ∧ HasRank G s} r

/--
(i) Must there be a largest subgroup of rank $r$ between $F$ and $H$?
-/
@[category research open, question, AMS 20]
theorem kourovka_20_11.i :
    ∀ (A : Type) (_ : Group A) (F H' : Subgroup A) (r : ℕ), Setup F H' r →
      ∃ G : Subgroup A, IsMinimalRankBetween F H' G r ∧
        ∀ G' : Subgroup A, IsMinimalRankBetween F H' G' r → G' ≤ G := by
  sorry

/--
(i$'$) Must $\langle G_1, G_2 \rangle$ have rank $r$ for any two subgroups $G_1, G_2$ of rank $r$
between $F$ and $H$?
-/
@[category research open, question, AMS 20]
theorem kourovka_20_11.i' :
    ∀ (A : Type) (_ : Group A) (F H' : Subgroup A) (r : ℕ), Setup F H' r →
      ∀ G₁ G₂ : Subgroup A, IsMinimalRankBetween F H' G₁ r →
        IsMinimalRankBetween F H' G₂ r → HasRank (G₁ ⊔ G₂) r := by
  sorry

/--
(ii) Must there be a smallest subgroup of rank $r$ between $F$ and $H$?
-/
@[category research open, question, AMS 20]
theorem kourovka_20_11.ii :
    ∀ (A : Type) (_ : Group A) (F H' : Subgroup A) (r : ℕ), Setup F H' r →
      ∃ G : Subgroup A, IsMinimalRankBetween F H' G r ∧
        ∀ G' : Subgroup A, IsMinimalRankBetween F H' G' r → G ≤ G' := by
  sorry

/--
(ii$'$) Must $G_1 \cap G_2$ have rank $r$ for any two subgroups $G_1, G_2$ of rank $r$ between
$F$ and $H$?
-/
@[category research open, question, AMS 20]
theorem kourovka_20_11.ii' :
    ∀ (A : Type) (_ : Group A) (F H' : Subgroup A) (r : ℕ), Setup F H' r →
      ∀ G₁ G₂ : Subgroup A, IsMinimalRankBetween F H' G₁ r →
        IsMinimalRankBetween F H' G₂ r → HasRank (G₁ ⊓ G₂) r := by
  sorry

/-- A subgroup of rank $r$ between $F$ and $H$ lies between $F$ and $H$. -/
@[category test, AMS 20]
theorem le_of_isMinimalRankBetween {A : Type*} [Group A] {F H' G : Subgroup A} {r : ℕ}
    (h : IsMinimalRankBetween F H' G r) : F ≤ G ∧ G ≤ H' :=
  ⟨h.1, h.2.1⟩

/-- The join of a subgroup with itself is itself, so (i$'$) holds for $G_1 = G_2$. -/
@[category test, AMS 20]
theorem hasRank_sup_self {A : Type*} [Group A] {G : Subgroup A} {r : ℕ} (h : HasRank G r) :
    HasRank (G ⊔ G) r := by
  rwa [sup_idem]

/-- The intersection of a subgroup with itself is itself, so (ii$'$) holds for $G_1 = G_2$. -/
@[category test, AMS 20]
theorem hasRank_inf_self {A : Type*} [Group A] {G : Subgroup A} {r : ℕ} (h : HasRank G r) :
    HasRank (G ⊓ G) r := by
  rwa [inf_idem]

end Kourovka.«20.11»
