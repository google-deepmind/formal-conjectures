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
# Problem 21.107

by I. V. Protasov

*Reference:* [The Kourovka Notebook](https://arxiv.org/abs/1401.0300v52), Problem 21.107.
-/

@[expose] public section

namespace Kourovka.«21.107»

/--
A sequence $\{F_n\}$ of pairwise disjoint finite subsets of a topological group is *expansive*
if for every nonempty open subset $U$ there is a number $m$ such that
$F_n \cap U \ne \emptyset$ for all $n > m$. (The empty set is excluded, since no set meets it.)
-/
def IsExpansiveSequence {G : Type*} [TopologicalSpace G] (F : ℕ → Set G) : Prop :=
  (∀ n, (F n).Finite) ∧ (∀ m n, m ≠ n → Disjoint (F m) (F n)) ∧
    ∀ U : Set G, IsOpen U → U.Nonempty → ∃ m, ∀ n > m, (F n ∩ U).Nonempty

/-- A topological group admits an expansive sequence. -/
def HasExpansiveSequence (G : Type*) [TopologicalSpace G] : Prop :=
  ∃ F : ℕ → Set G, IsExpansiveSequence F

/--
Suppose that a countable topological group $G$ can be partitioned into countably many dense
subsets. Is it true that in $G$ there exists an expansive sequence?
-/
@[category research open, question, AMS 20 22]
theorem kourovka_21_107 :
    ∀ (G : Type) (_ : Group G) (_ : TopologicalSpace G) (_ : IsTopologicalGroup G),
      Countable G →
        (∃ A : ℕ → Set G, (∀ m n, m ≠ n → Disjoint (A m) (A n)) ∧ (⋃ n, A n) = Set.univ ∧
          ∀ n, Dense (A n)) →
        HasExpansiveSequence G := by
  sorry

/-- An expansive sequence consists of finite sets. -/
@[category test, AMS 20]
theorem finite_of_isExpansiveSequence {G : Type*} [TopologicalSpace G] {F : ℕ → Set G}
    (hF : IsExpansiveSequence F) (n : ℕ) : (F n).Finite :=
  hF.1 n

/-- In a discrete space, an expansive sequence would have to meet every singleton eventually,
which is impossible for pairwise disjoint sets. -/
@[category test, AMS 20]
theorem not_hasExpansiveSequence_of_discrete {G : Type*} [TopologicalSpace G] [DiscreteTopology G]
    [Nonempty G] : ¬ HasExpansiveSequence G := by
  rintro ⟨F, -, hdisj, hexp⟩
  obtain ⟨x⟩ := ‹Nonempty G›
  obtain ⟨m, hm⟩ := hexp {x} (isOpen_discrete _) ⟨x, rfl⟩
  obtain ⟨a, ha, hax⟩ := hm (m + 1) (Nat.lt_succ_self m)
  obtain ⟨b, hb, hbx⟩ := hm (m + 2) (by omega)
  rw [Set.mem_singleton_iff] at hax hbx
  subst hax
  subst hbx
  exact Set.disjoint_left.mp (hdisj (m + 1) (m + 2) (by omega)) ha hb

/-- The whole group is dense in itself. -/
@[category test, AMS 20]
theorem dense_univ_self {G : Type*} [TopologicalSpace G] : Dense (Set.univ : Set G) :=
  dense_univ

end Kourovka.«21.107»
