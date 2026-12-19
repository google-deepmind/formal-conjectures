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
public import Mathlib.Combinatorics.SimpleGraph.Connectivity.Connected
public import Mathlib.Combinatorics.SimpleGraph.LineGraph
public import Mathlib.Combinatorics.SimpleGraph.Prod
public import Mathlib.Order.Lattice.Nat

@[expose] public section

/-!
Dominating sets and domination numbers

This file introduces dominating sets and related invariants.

Main definitions

* `SimpleGraph.IsDominating`   : A set of vertices that dominates all vertices.
* `SimpleGraph.IsNDominatingSet` : A dominating set with `n` vertices.
* `SimpleGraph.dominationNumber` : The domination number of a graph.
* `SimpleGraph.IsTotalDominating` : A total dominating set.
* `SimpleGraph.IsTotalNDominatingSet` : A total dominating set with `n` vertices.
* `SimpleGraph.totalDominationNumber` : The total domination number.
* `SimpleGraph.IsKDominating` : A set such that every vertex outside it has `k` neighbours in it.
* `SimpleGraph.kDominationNumber` : The `k`-domination number.

Future work should extend this file with connected, independent, and power
variants as well as domination-related lemmas.
-/

namespace SimpleGraph

variable {α : Type*} {G : SimpleGraph α} [Fintype α] [DecidableEq α]

/-! ### Dominating sets -/

/-- A set `D` is a dominating set for `G` if every vertex of `G` is either in
`D` or adjacent to a vertex of `D`. -/
def IsDominating (G : SimpleGraph α) (D : Set α) : Prop :=
  ∀ v, v ∈ D ∨ ∃ w ∈ D, G.Adj v w

/-- An `n`-dominating set is a dominating set with `n` vertices. -/
@[mk_iff]
structure IsNDominatingSet (n : ℕ) (D : Finset α) : Prop where
  isDominating : G.IsDominating D
  card_eq : D.card = n

/-! ### Domination number -/

/-- The domination number of a graph `G` is the minimum size of a dominating
set. It is `0` if there are no vertices. -/
noncomputable def dominationNumber (G : SimpleGraph α) : ℕ :=
  sInf {n | ∃ D : Finset α, G.IsNDominatingSet n D}

/-- Computable domination number via powerset enumeration. -/
def computable_dom_num (G : SimpleGraph α) [DecidableRel G.Adj] : ℕ :=
  (Finset.univ.powerset.filter (fun D : Finset α =>
    ∀ v : α, v ∈ D ∨ ∃ w ∈ D, G.Adj v w)).inf'
    ⟨Finset.univ, Finset.mem_filter.mpr
      ⟨Finset.mem_powerset.mpr (Finset.subset_univ _),
       fun v => Or.inl (Finset.mem_univ v)⟩⟩
    Finset.card

/-! ### Total domination -/

/-- A set `D` is a total dominating set if every vertex is adjacent to a vertex
in `D`. -/
def IsTotalDominating (G : SimpleGraph α) (D : Set α) : Prop :=
  ∀ v, ∃ w ∈ D, G.Adj v w

/-- An `n`-total dominating set is a total dominating set with `n` vertices. -/
@[mk_iff]
structure IsTotalNDominatingSet (n : ℕ) (D : Finset α) : Prop where
  isTotalDominating : G.IsTotalDominating D
  card_eq : D.card = n

/-- The total domination number of `G`. -/
noncomputable def totalDominationNumber (G : SimpleGraph α) : ℕ :=
  sInf {n | ∃ D : Finset α, G.IsTotalNDominatingSet n D}

/-! ### Connected domination -/

/-- A set is a connected dominating set if it is dominating and induces a
connected subgraph. -/
def IsConnectedDominating (G : SimpleGraph α) (D : Set α) : Prop :=
  G.IsDominating D ∧ (G.induce D).Connected

/-- The connected domination number of `G`. -/
noncomputable def connectedDominationNumber (G : SimpleGraph α) : ℕ :=
  sInf {n | ∃ D : Finset α, G.IsConnectedDominating (D : Set α) ∧ D.card = n}

/-! ### Independent domination -/

def IsIndepDominating (G : SimpleGraph α) (D : Set α) : Prop :=
  G.IsIndepSet D ∧ G.IsDominating D

@[mk_iff]
structure IsNIndepDominatingSet (n : ℕ) (D : Finset α) : Prop where
  isIndep : G.IsIndepSet D
  isDominating : G.IsDominating D
  card_eq : D.card = n

noncomputable def indepDominationNumber (G : SimpleGraph α) : ℕ :=
  sInf {n | ∃ D : Finset α, G.IsNIndepDominatingSet n D}

/-! ### `k`-domination -/

/-- A set `D` is `k`-dominating for `G` if every vertex outside `D` has at least `k`
neighbours in `D`. -/
def IsKDominating (G : SimpleGraph α) [DecidableRel G.Adj] (k : ℕ) (D : Finset α) : Prop :=
  ∀ v ∉ D, k ≤ (D.filter (G.Adj v)).card

instance (G : SimpleGraph α) [DecidableRel G.Adj] (k : ℕ) (D : Finset α) :
    Decidable (G.IsKDominating k D) := by
  unfold IsKDominating; infer_instance

/-- The `k`-domination number of `G`: the minimum size of a `k`-dominating set. -/
noncomputable def kDominationNumber (G : SimpleGraph α) [DecidableRel G.Adj] (k : ℕ) : ℕ :=
  sInf {n | ∃ D : Finset α, G.IsKDominating k D ∧ D.card = n}

omit [Fintype α] [DecidableEq α] in
/-- A `k`-dominating set bounds the `k`-domination number. -/
lemma kDominationNumber_le_of_isKDominating (G : SimpleGraph α) [DecidableRel G.Adj] {k : ℕ}
    {D : Finset α} (hD : G.IsKDominating k D) : G.kDominationNumber k ≤ D.card :=
  Nat.sInf_le ⟨D, hD, rfl⟩

omit [DecidableEq α] in
/-- The vertex set is `k`-dominating, so the `k`-domination number is at most the order. -/
lemma kDominationNumber_le_card (G : SimpleGraph α) [DecidableRel G.Adj] (k : ℕ) :
    G.kDominationNumber k ≤ Fintype.card α :=
  kDominationNumber_le_of_isKDominating G (D := Finset.univ) (by simp [IsKDominating])

example : (⊤ : SimpleGraph (Fin 3)).IsKDominating 2 {0, 1} := by decide

example : ¬ (⊤ : SimpleGraph (Fin 3)).IsKDominating 2 {0} := by decide

/-! ### Vertex and edge covers -/

/-- A set of edges is an edge cover if every vertex is incident to some edge in it. -/
def IsEdgeCover (G : SimpleGraph α) (M : Set (Sym2 α)) : Prop :=
  M ⊆ G.edgeSet ∧ ∀ v, ∃ e ∈ M, v ∈ e

/-- The minimum edge cover number of `G`. -/
noncomputable def edgeCoverNumber (G : SimpleGraph α) : ℕ :=
  sInf {n | ∃ M : Finset (Sym2 α), G.IsEdgeCover (M : Set (Sym2 α)) ∧ M.card = n}

/-! ### Edge domination -/

def edgesAdjacent (e e' : Sym2 α) : Prop := ∃ v, v ∈ e ∧ v ∈ e'

/-- An edge dominating set consists of edges of `G` and meets every other edge at an endpoint. -/
def IsEdgeDominating (G : SimpleGraph α) (M : Set (Sym2 α)) : Prop :=
  M ⊆ G.edgeSet ∧ ∀ ⦃e⦄, e ∈ G.edgeSet → e ∈ M ∨ ∃ e' ∈ M, edgesAdjacent e e'

@[mk_iff]
structure IsNEdgeDominatingSet (n : ℕ) (M : Finset (Sym2 α)) : Prop where
  isDominating : G.IsEdgeDominating (M : Set (Sym2 α))
  card_eq : M.card = n

noncomputable def edgeDominationNumber (G : SimpleGraph α) : ℕ :=
  sInf {n | ∃ M : Finset (Sym2 α), G.IsNEdgeDominatingSet n M}

omit [Fintype α] [DecidableEq α] in
/-- Edge domination in `G` is vertex domination in its line graph. -/
theorem isEdgeDominating_iff_lineGraph (M : Set (Sym2 α)) :
    G.IsEdgeDominating M ↔ M ⊆ G.edgeSet ∧ G.lineGraph.IsDominating (Subtype.val ⁻¹' M) := by
  constructor
  · rintro ⟨hM, h⟩
    refine ⟨hM, fun e ↦ ?_⟩
    by_cases he : (e : Sym2 α) ∈ M
    · exact Or.inl he
    · obtain ⟨f, hf, hef⟩ := (h e.property).resolve_left he
      refine Or.inr ⟨⟨f, hM hf⟩, hf, lineGraph_adj_iff_exists.2 ⟨?_, hef⟩⟩
      rintro rfl
      exact he hf
  · rintro ⟨hM, h⟩
    refine ⟨hM, fun {e} he ↦ ?_⟩
    rcases h ⟨e, he⟩ with hmem | ⟨f, hf, hef⟩
    · exact Or.inl hmem
    · exact Or.inr ⟨f, hf, (lineGraph_adj_iff_exists.1 hef).2⟩

omit [Fintype α] [DecidableEq α] in
/-- The edge domination number equals the domination number of the line graph. -/
theorem edgeDominationNumber_eq_dominationNumber_lineGraph (G : SimpleGraph α) :
    G.edgeDominationNumber = G.lineGraph.dominationNumber := by
  classical
  unfold edgeDominationNumber dominationNumber
  congr 1
  ext n
  constructor
  · rintro ⟨M, hM, rfl⟩
    refine ⟨M.subtype (· ∈ G.edgeSet), ?_, ?_⟩
    · convert ((isEdgeDominating_iff_lineGraph _).1 hM).2 using 1
      exact Set.ext fun _ ↦ Finset.mem_subtype
    · rw [Finset.card_subtype, Finset.filter_eq_self.2 fun _ he ↦ hM.1 he]
  · rintro ⟨D, hD, rfl⟩
    refine ⟨D.map (Function.Embedding.subtype _), ?_, Finset.card_map _⟩
    apply (isEdgeDominating_iff_lineGraph _).2
    refine ⟨Finset.map_subtype_subset D, ?_⟩
    simpa only [Finset.coe_map, Function.Embedding.coe_subtype,
      Set.preimage_image_eq _ Subtype.val_injective] using hD

/-! ### Domination equivalence -/

theorem dom_num_eq_computable (G : SimpleGraph α) [DecidableRel G.Adj] :
    dominationNumber G = computable_dom_num G := by
  unfold SimpleGraph.dominationNumber SimpleGraph.computable_dom_num
  apply le_antisymm
  · apply csInf_le ⟨0, fun _ _ => Nat.zero_le _⟩
    simp only [Set.mem_ofPred_eq]
    obtain ⟨D, hD_mem, hD_card⟩ := Finset.exists_mem_eq_inf' _ Finset.card
    exact ⟨D, hD_card ▸ ⟨(Finset.mem_filter.mp hD_mem).2, rfl⟩⟩
  · apply le_csInf
    · exact ⟨Fintype.card α, Finset.univ,
        ⟨fun v => Or.inl (Finset.mem_univ v), Finset.card_univ⟩⟩
    · intro b hb
      obtain ⟨D, hD⟩ := hb
      rw [← hD.card_eq]
      exact Finset.inf'_le _
        (Finset.mem_filter.mpr ⟨Finset.mem_powerset.mpr (Finset.subset_univ _),
          hD.isDominating⟩)

/-! ### Domination number of Cartesian products -/

omit [DecidableEq α] in
/-- The set `Finset.univ` is a dominating set of any graph, so the set of sizes of dominating
sets is nonempty and `dominationNumber` is attained by some dominating set. -/
lemma exists_isNDominatingSet_dominationNumber
    (G : SimpleGraph α) :
    ∃ D : Finset α, G.IsNDominatingSet G.dominationNumber D := by
  have hne : {n | ∃ D : Finset α, G.IsNDominatingSet n D}.Nonempty :=
    ⟨_, Finset.univ, ⟨fun v => Or.inl (Finset.mem_univ v), rfl⟩⟩
  exact Nat.sInf_mem hne

omit [Fintype α] [DecidableEq α] in
/-- If `D` is a dominating set of `G` with `n` elements then `γ(G) ≤ n`. -/
lemma dominationNumber_le_of_isDominating
    (G : SimpleGraph α) (D : Finset α) (hD : G.IsDominating D) :
    G.dominationNumber ≤ D.card :=
  Nat.sInf_le ⟨D, hD, rfl⟩

/--
**Projection bound: `γ(G) ≤ γ(G □ H)` whenever `H` has a vertex.**

Projecting a dominating set of `G □ H` onto the first coordinate yields a dominating set of
`G` of no larger size: a vertex `(v, b)` is dominated by some `(w, c)` with either `v = w`
(so `v` lies in the projection) or `G.Adj v w` (so `v` is dominated by `w` in the projection).
-/
theorem dominationNumber_le_dominationNumber_boxProd
    {β : Type*} [Fintype β] [DecidableEq β] [Nonempty β]
    (G : SimpleGraph α) (H : SimpleGraph β) :
    G.dominationNumber ≤ (G □ H).dominationNumber := by
  obtain ⟨D, hD, hcard⟩ := exists_isNDominatingSet_dominationNumber (G □ H)
  refine le_trans (dominationNumber_le_of_isDominating G (D.image Prod.fst) ?_) ?_
  · intro v
    obtain ⟨b⟩ := ‹Nonempty β›
    rcases hD (v, b) with h | ⟨⟨w, c⟩, hw, hadj⟩
    · exact Or.inl (Finset.mem_coe.mpr (Finset.mem_image_of_mem Prod.fst (Finset.mem_coe.mp h)))
    · rw [boxProd_adj] at hadj
      rcases hadj with ⟨hvw, -⟩ | ⟨-, hvw⟩
      · exact Or.inr ⟨w, Finset.mem_coe.mpr (Finset.mem_image_of_mem Prod.fst (Finset.mem_coe.mp hw)),
          hvw⟩
      · obtain rfl : v = w := hvw
        exact Or.inl (Finset.mem_coe.mpr (Finset.mem_image_of_mem Prod.fst (Finset.mem_coe.mp hw)))
  · exact hcard ▸ Finset.card_image_le

end SimpleGraph
