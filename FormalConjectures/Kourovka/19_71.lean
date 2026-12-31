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
# Kourovka Problem 19.71

Let $\mathcal{S}$ be the class of nondiscrete compactly generated topologically simple
totally disconnected locally compact groups. Can a group in $\mathcal{S}$ have the property
that every element normalizes a compact open subgroup?

*References:*
* G. Willis, The Kourovka Notebook, Problem 19.71.
-/

@[expose] public section

namespace Kourovka.«19.71»

/-- A topological group is compactly generated when a compact subset generates it. -/
def CompactlyGenerated (G : Type*) [Group G] [TopologicalSpace G] : Prop :=
  ∃ K : Set G, IsCompact K ∧ Subgroup.closure K = ⊤

/-- A topological group is topologically simple when it is nontrivial and has no nontrivial
proper closed normal subgroup. -/
def TopologicallySimple (G : Type*) [Group G] [TopologicalSpace G] : Prop :=
  Nontrivial G ∧ ∀ N : Subgroup G, N.Normal → IsClosed (N : Set G) → N = ⊥ ∨ N = ⊤

/-- `g` normalizes the subgroup `U`. -/
def Normalizes {G : Type*} [Group G] (g : G) (U : Subgroup G) : Prop :=
  ∀ u, u ∈ U ↔ g * u * g⁻¹ ∈ U

/-- Every element normalizes some compact open subgroup. -/
def EveryElementNormalizesCompactOpen (G : Type*) [Group G] [TopologicalSpace G] : Prop :=
  ∀ g : G, ∃ U : Subgroup G, IsCompact (U : Set G) ∧ IsOpen (U : Set G) ∧ Normalizes g U

/--
**Kourovka 19.71.**

Can a nondiscrete compactly generated topologically simple totally disconnected locally
compact group have every element normalize a compact open subgroup?
-/
@[category research open, question, AMS 20 22]
theorem kourovka_19_71 :
    ∃ (G : Type) (_ : Group G) (_ : TopologicalSpace G) (_ : IsTopologicalGroup G)
      (_ : LocallyCompactSpace G) (_ : TotallyDisconnectedSpace G),
      ¬ DiscreteTopology G ∧ CompactlyGenerated G ∧ TopologicallySimple G ∧
        EveryElementNormalizesCompactOpen G := by
  sorry

/-- The identity normalizes every subgroup. -/
@[category test, AMS 20]
theorem one_normalizes (G : Type*) [Group G] (U : Subgroup G) : Normalizes (1 : G) U := by
  intro u
  simp

/-- The whole group is closed. -/
@[category test, AMS 22]
theorem univ_closed (G : Type*) [TopologicalSpace G] : IsClosed (Set.univ : Set G) :=
  isClosed_univ

/-- A compact group is compactly generated. -/
@[category test, AMS 20 22]
theorem compact_compactlyGenerated (G : Type*) [Group G] [TopologicalSpace G] [CompactSpace G] :
    CompactlyGenerated G :=
  ⟨Set.univ, isCompact_univ, by simp⟩

/-- If every element normalizes a compact open subgroup, then the identity does. -/
@[category test, AMS 20 22]
theorem identity_normalizes_of_every {G : Type*} [Group G] [TopologicalSpace G]
    (h : EveryElementNormalizesCompactOpen G) :
    ∃ U : Subgroup G, IsCompact (U : Set G) ∧ IsOpen (U : Set G) ∧ Normalizes (1 : G) U :=
  h 1

end Kourovka.«19.71»
