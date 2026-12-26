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
# Problem 2.78

by P. I. Trofimov

*References:*
- [The Kourovka Notebook](https://arxiv.org/abs/1401.0300v52), Problem 2.78.
-/

@[expose] public section

namespace Kourovka.«2.78»

/-- The systems of a group $G$: for each order $m$, the set of all subgroups of order $m$,
provided that this set contains at least one non-normal subgroup. -/
def nonnormalSystems (G : Type*) [Group G] : Set (Set (Subgroup G)) :=
  {S | ∃ m : ℕ, S = {H : Subgroup G | Nat.card H = m} ∧ ∃ H ∈ S, ¬ H.Normal}

/-- The number of systems of $G$ consisting of all subgroups of one order and containing a
non-normal subgroup. -/
noncomputable def systemCount (G : Type*) [Group G] : ℕ :=
  (nonnormalSystems G).ncard

/-- A soluble group-theoretic number: a positive integer $k$ such that every finite group with
exactly $k$ systems is soluble. -/
def solubleNumbers : Set ℕ :=
  {k | 0 < k ∧ ∀ (G : Type) [Group G] [Finite G], systemCount G = k → Group.IsSolvable G}

/-- A composite group-theoretic number: a positive integer $k$ such that no simple finite group
has exactly $k$ systems. -/
def compositeNumbers : Set ℕ :=
  {k | 0 < k ∧ ∀ (G : Type) [Group G] [Finite G], systemCount G = k → ¬ IsSimpleGroup G}

/-- An absolutely simple group-theoretic number: a positive integer $k$ such that some simple
finite group has exactly $k$ systems, and no non-soluble non-simple finite group has exactly
$k$ systems. -/
def absolutelySimpleNumbers : Set ℕ :=
  {k | 0 < k ∧
    (∃ (G : Type) (_ : Group G) (_ : Finite G), systemCount G = k ∧ IsSimpleGroup G) ∧
    ∀ (G : Type) [Group G] [Finite G], systemCount G = k →
      Group.IsSolvable G ∨ IsSimpleGroup G}

/-- Is the set of soluble group-theoretic numbers infinite? -/
@[category research open, question, AMS 20]
theorem kourovka_2_78.parts.i : solubleNumbers.Infinite := by
  sorry

/-- Is the set of absolutely simple group-theoretic numbers infinite? -/
@[category research open, question, AMS 20]
theorem kourovka_2_78.parts.ii : absolutelySimpleNumbers.Infinite := by
  sorry

/-- Do there exist composite group-theoretic numbers that are not soluble group-theoretic
numbers? -/
@[category research open, question, AMS 20]
theorem kourovka_2_78.parts.iii :
    ∃ k : ℕ, k ∈ compositeNumbers ∧ k ∉ solubleNumbers := by
  sorry

/-- A group in which every subgroup is normal has no such systems. -/
@[category test, AMS 20]
theorem nonnormalSystems_of_commGroup (G : Type*) [CommGroup G] :
    nonnormalSystems G = ∅ := by
  ext S
  simp only [nonnormalSystems, Set.mem_ofPred_eq, Set.mem_empty_iff_false, iff_false]
  rintro ⟨m, _, H, _, hH⟩
  exact hH inferInstance

end Kourovka.«2.78»
