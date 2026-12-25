/-
Copyright 2025 The Formal Conjectures Authors.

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

public import Mathlib.Combinatorics.SimpleGraph.Clique
public import Mathlib.Data.ENat.Lattice
public import Mathlib.Order.CompletePartialOrder

@[expose] public section

namespace SimpleGraph
variable {V : Type*} {G : SimpleGraph V}

open Finset List

@[inherit_doc] scoped notation "α(" G ")" => indepNum G

@[simp] lemma indepNum_of_isEmpty [IsEmpty V] : α(G) = 0 := by
  simp [indepNum, isNIndepSet_iff, Subsingleton.elim _ ∅]

@[simp] lemma indepNum_pos [Finite V] [Nonempty V] : 0 < α(G) := by
  cases nonempty_fintype V
  obtain ⟨v⟩ := ‹Nonempty V›
  rw [← Nat.add_one_le_iff]
  exact le_csSup ⟨Nat.card V, by simp [mem_upperBounds, isNIndepSet_iff, Finset.card_le_univ]⟩
    ⟨{v}, by simp [isNIndepSet_iff]⟩

/-- Infinite graphs: definitions for clique number so that the clique number of a graph
with unbounded clique size is `∞` rather than 0.
-/
noncomputable
def ecliqueNum {V : Type} (G : SimpleGraph V) : ℕ∞ := ⨆ (s : Finset V) (_ : G.IsClique s), #s

/-- The set of sizes of the cliques (maximal complete subgraphs) of `G`. -/
def cliqueSizes {V : Type} (G : SimpleGraph V) : Set ℕ :=
  { k | ∃ S : Finset V, Maximal (fun T : Finset V => G.IsClique (T : Set V)) S ∧ S.card = k }

/-- `s` is a maximal clique of `G` with at least two vertices. -/
def IsBigMaximalClique (G : SimpleGraph V) (s : Finset V) : Prop :=
  Maximal (fun t : Finset V ↦ G.IsClique (t : Set V)) s ∧ 2 ≤ s.card

/-- `T` meets every maximal clique of `G` with at least two vertices. -/
def IsCliqueTransversal (G : SimpleGraph V) (T : Finset V) : Prop :=
  ∀ s, G.IsBigMaximalClique s → ∃ v ∈ s, v ∈ T

/-- The clique transversal number $\tau(G)$: the minimal number of vertices that meet every
maximal clique of `G` with at least two vertices, so isolated vertices are not counted. -/
noncomputable def cliqueTransversalNumber (G : SimpleGraph V) : ℕ :=
  sInf {k | ∃ T : Finset V, G.IsCliqueTransversal T ∧ T.card = k}

/-- A bound on the clique transversal number is equivalent to finding a set of the
prescribed size containing no maximal clique of order at least two. -/
theorem cliqueTransversalNumber_add_le_card_iff [Fintype V] {k : ℕ} :
    G.cliqueTransversalNumber + k ≤ Fintype.card V ↔
      ∃ S : Finset V, S.card = k ∧ ∀ C, G.IsBigMaximalClique C → ¬ C ⊆ S := by
  classical
  constructor
  · intro h
    have hu : G.IsCliqueTransversal univ := by
      intro C hC
      obtain ⟨v, hv⟩ := Finset.card_pos.mp (lt_of_lt_of_le (by decide : 0 < 2) hC.2)
      exact ⟨v, hv, mem_univ v⟩
    obtain ⟨T, hT, hcard⟩ : ∃ T : Finset V, G.IsCliqueTransversal T ∧
        T.card = G.cliqueTransversalNumber :=
      Nat.sInf_mem (s := {j | ∃ T : Finset V, G.IsCliqueTransversal T ∧ T.card = j})
        ⟨_, univ, hu, rfl⟩
    have hsize : k ≤ Tᶜ.card := by rw [Finset.card_compl, hcard]; omega
    obtain ⟨S, hS, hSk⟩ := Finset.exists_subset_card_eq hsize
    refine ⟨S, hSk, fun C hC hCS ↦ ?_⟩
    obtain ⟨v, hv, hvT⟩ := hT C hC
    exact mem_compl.mp (hS (hCS hv)) hvT
  · rintro ⟨S, rfl, hS⟩
    have hT : G.IsCliqueTransversal Sᶜ := by
      intro C hC
      obtain ⟨v, hv, hvS⟩ := Finset.not_subset.mp (hS C hC)
      exact ⟨v, hv, mem_compl.mpr hvS⟩
    have h : G.cliqueTransversalNumber ≤ Sᶜ.card :=
      Nat.sInf_le (s := {j | ∃ T : Finset V, G.IsCliqueTransversal T ∧ T.card = j})
        (show ∃ T : Finset V, G.IsCliqueTransversal T ∧ T.card = Sᶜ.card from ⟨_, hT, rfl⟩)
    rw [Finset.card_compl] at h
    have := S.card_le_univ
    omega

open scoped Classical in
/-- The triangles of `G` containing the edge `uv`, that is, the `3`-cliques of `G` whose vertex
set contains both endpoints of `uv`. -/
noncomputable def trianglesContaining {α : Type*} [Fintype α] (G : SimpleGraph α)
    (uv : Sym2 α) : Finset (Finset α) :=
  (G.cliqueFinset 3).filter (fun t ↦ uv.toFinset ⊆ t)


/-- `T` is a family of edge-disjoint triangles in `G`: every member is a triangle of `G`, and
two distinct members share at most one vertex. -/
def IsTrianglePacking [DecidableEq V] (G : SimpleGraph V) (T : Finset (Finset V)) : Prop :=
  (∀ t ∈ T, G.IsNClique 3 t) ∧ (T : Set (Finset V)).Pairwise (fun s t ↦ (s ∩ t).card ≤ 1)

/-- `G` can be made triangle-free by deleting at most `m` of its edges. -/
def CanBeMadeTriangleFree (G : SimpleGraph V) (m : ℕ) : Prop :=
  ∃ S : Finset (Sym2 V), (S : Set (Sym2 V)) ⊆ G.edgeSet ∧ S.card ≤ m ∧
    (G.deleteEdges (S : Set (Sym2 V))).CliqueFree 3

end SimpleGraph
