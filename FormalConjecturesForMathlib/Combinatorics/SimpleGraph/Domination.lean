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

public import Mathlib.Combinatorics.SimpleGraph.Acyclic
public import Mathlib.Combinatorics.SimpleGraph.Clique
public import Mathlib.Combinatorics.SimpleGraph.Connectivity.Connected
public import Mathlib.Combinatorics.SimpleGraph.Diam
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

def IsEdgeDominating (G : SimpleGraph α) (M : Set (Sym2 α)) : Prop :=
  ∀ ⦃e⦄, e ∈ G.edgeSet → e ∈ M ∨ ∃ e' ∈ M, edgesAdjacent e e'

@[mk_iff]
structure IsNEdgeDominatingSet (n : ℕ) (M : Finset (Sym2 α)) : Prop where
  isDominating : G.IsEdgeDominating (M : Set (Sym2 α))
  card_eq : M.card = n

noncomputable def edgeDominationNumber (G : SimpleGraph α) : ℕ :=
  sInf {n | ∃ M : Finset (Sym2 α), G.IsNEdgeDominatingSet n M}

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

/-! ### Total domination lower bound in trees -/

omit [Fintype α] [DecidableEq α] in
/-- In a tree `G`, every path realizes the graph distance between its endpoints. -/
lemma IsTree.dist_eq_length_of_isPath (hT : G.IsTree) {u v : α} {p : G.Walk u v}
    (hp : p.IsPath) : G.dist u v = p.length := by
  obtain ⟨q, hq, hqlen⟩ := hT.connected.exists_path_of_dist u v
  rw [← hqlen, (hT.existsUnique_path u v).unique hq hp]

omit [Fintype α] [DecidableEq α] in
/-- In a tree `G`, the distance between two vertices along a path `p` equals the difference
of their indices. -/
lemma IsTree.dist_getVert_eq_sub (hT : G.IsTree) {x y : α} {p : G.Walk x y}
    (hp : p.IsPath) {a b : ℕ} (hab : a ≤ b) (hb : b ≤ p.length) :
    G.dist (p.getVert a) (p.getVert b) = b - a := by
  have hle : ∀ i k, i + k ≤ p.length → G.dist (p.getVert i) (p.getVert (i + k)) ≤ k := by
    intro i k
    induction k with
    | zero => intro _; simp
    | succ k ih =>
      intro hk
      have hadj : G.Adj (p.getVert (i + k)) (p.getVert (i + k + 1)) :=
        p.adj_getVert_succ (by omega)
      calc G.dist (p.getVert i) (p.getVert (i + k + 1))
          ≤ G.dist (p.getVert i) (p.getVert (i + k)) +
            G.dist (p.getVert (i + k)) (p.getVert (i + k + 1)) := hT.connected.dist_triangle
        _ ≤ k + 1 := Nat.add_le_add (ih (by omega)) (G.dist_le (.cons hadj .nil))
  have h1 : G.dist x (p.getVert a) ≤ a := by
    simpa [Walk.getVert_zero] using hle 0 a (by omega)
  have h2 : G.dist (p.getVert a) (p.getVert b) ≤ b - a := by
    simpa [Nat.add_sub_of_le hab] using hle a (b - a) (by omega)
  have h3 : G.dist (p.getVert b) y ≤ p.length - b := by
    have := hle b (p.length - b) (by omega)
    simpa [Nat.add_sub_of_le hb, Walk.getVert_length] using this
  have htot : p.length ≤ G.dist x (p.getVert a) + G.dist (p.getVert a) (p.getVert b) +
      G.dist (p.getVert b) y := by
    calc p.length = G.dist x y := (hT.dist_eq_length_of_isPath hp).symm
      _ ≤ G.dist x (p.getVert b) + G.dist (p.getVert b) y := hT.connected.dist_triangle
      _ ≤ G.dist x (p.getVert a) + G.dist (p.getVert a) (p.getVert b) +
            G.dist (p.getVert b) y := Nat.add_le_add_right hT.connected.dist_triangle _
  omega

omit [Fintype α] in
/-- In a tree `G`, every vertex has at most two neighbours on any simple path `p`. -/
lemma IsTree.card_filter_adj_path_le_two (hT : G.IsTree) {x y : α} {p : G.Walk x y}
    (hp : p.IsPath) (u : α) [DecidablePred (G.Adj u)] :
    (p.support.toFinset.filter (G.Adj u)).card ≤ 2 := by
  classical
  let S := (Finset.range (p.length + 1)).filter fun i => G.Adj u (p.getVert i)
  have hsub : p.support.toFinset.filter (G.Adj u) ⊆ S.image p.getVert := by
    intro v hv
    obtain ⟨hv_supp, hadj⟩ := Finset.mem_filter.mp hv
    obtain ⟨i, rfl, hi⟩ := Walk.mem_support_iff_exists_getVert.mp (List.mem_toFinset.mp hv_supp)
    exact Finset.mem_image.mpr ⟨i, Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (by omega), hadj⟩,
      rfl⟩
  refine ((Finset.card_le_card hsub).trans Finset.card_image_le).trans ?_
  rcases S.eq_empty_or_nonempty with hS | hS
  · simp [hS]
  · let i₀ := S.min' hS
    have hi₀ : i₀ ∈ S := Finset.min'_mem S hS
    have hi₀_adj : G.Adj u (p.getVert i₀) := (Finset.mem_filter.mp hi₀).2
    have hS_sub : S ⊆ {i₀, i₀ + 2} := by
      intro j hj
      have hj_le : j ≤ p.length :=
        Nat.lt_succ_iff.mp (Finset.mem_range.mp (Finset.mem_filter.mp hj).1)
      have hj_adj : G.Adj u (p.getVert j) := (Finset.mem_filter.mp hj).2
      have hij : i₀ ≤ j := Finset.min'_le S j hj
      have hdist_eq : G.dist (p.getVert i₀) (p.getVert j) = j - i₀ :=
        hT.dist_getVert_eq_sub hp hij hj_le
      have hdist_le : G.dist (p.getVert i₀) (p.getVert j) ≤ 2 := by
        calc G.dist (p.getVert i₀) (p.getVert j)
            ≤ G.dist (p.getVert i₀) u + G.dist u (p.getVert j) := hT.connected.dist_triangle
          _ ≤ 1 + 1 := Nat.add_le_add (G.dist_le (.cons hi₀_adj.symm .nil))
              (G.dist_le (.cons hj_adj .nil))
      have hne1 : j ≠ i₀ + 1 := by
        rintro rfl
        have hadj1 : G.Adj (p.getVert i₀) (p.getVert (i₀ + 1)) := p.adj_getVert_succ (by omega)
        have hd1 : G.dist u (p.getVert i₀) = 1 := G.dist_eq_one_iff_adj.mpr hi₀_adj
        have hd2 : G.dist u (p.getVert (i₀ + 1)) = 1 := G.dist_eq_one_iff_adj.mpr hj_adj
        exact hT.dist_ne_of_adj u hadj1 (hd1.trans hd2.symm)
      simp only [Finset.mem_insert, Finset.mem_singleton]
      omega
    exact (Finset.card_le_card hS_sub).trans (Finset.card_le_two)

/-- In a nontrivial finite tree `G`, the total domination number satisfies
`G.diam + 1 ≤ 2 * G.totalDominationNumber`. -/
theorem IsTree.diam_add_one_le_two_mul_totalDominationNumber [Nontrivial α] (hT : G.IsTree) :
    G.diam + 1 ≤ 2 * G.totalDominationNumber := by
  classical
  have hne : {n | ∃ D : Finset α, G.IsTotalNDominatingSet n D}.Nonempty := by
    refine ⟨Fintype.card α, Finset.univ, ⟨fun v => ?_, Finset.card_univ⟩⟩
    obtain ⟨w, hvw⟩ := exists_ne v
    obtain ⟨p⟩ := hT.connected v w
    cases p with
    | nil => exact absurd rfl hvw.symm
    | @cons _ z _ hadj _ => exact ⟨z, Finset.mem_coe.mpr (Finset.mem_univ z), hadj⟩
  obtain ⟨D, hD_dom, hD_card⟩ := Nat.sInf_mem hne
  change D.card = G.totalDominationNumber at hD_card
  rw [← hD_card]
  obtain ⟨x, y, hxy⟩ := G.exists_dist_eq_diam
  obtain ⟨p, hp, hplen⟩ := hT.connected.exists_path_of_dist x y
  have hcard : p.support.toFinset.card = G.diam + 1 := by
    rw [List.toFinset_card_of_nodup hp.support_nodup, Walk.length_support, hplen, hxy]
  rw [← hcard]
  have h1 : p.support.toFinset.card ≤
      ∑ v ∈ p.support.toFinset, (D.filter (G.Adj v)).card := by
    calc p.support.toFinset.card
        = ∑ _v ∈ p.support.toFinset, 1 := by simp
      _ ≤ ∑ v ∈ p.support.toFinset, (D.filter (G.Adj v)).card := by
          refine Finset.sum_le_sum fun v _ => Finset.card_pos.mpr ?_
          obtain ⟨u, huD, hadj⟩ := hD_dom v
          exact ⟨u, Finset.mem_filter.mpr ⟨Finset.mem_coe.mp huD, hadj⟩⟩
  have hswap : ∑ v ∈ p.support.toFinset, (D.filter (G.Adj v)).card =
      ∑ u ∈ D, (p.support.toFinset.filter (G.Adj u)).card := by
    simp_rw [Finset.card_filter]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun u _ => Finset.sum_congr rfl fun v _ => ?_
    simp [G.adj_comm]
  calc p.support.toFinset.card
      ≤ ∑ u ∈ D, (p.support.toFinset.filter (G.Adj u)).card := hswap ▸ h1
    _ ≤ ∑ _u ∈ D, 2 := Finset.sum_le_sum fun u _ => hT.card_filter_adj_path_le_two hp u
    _ = 2 * D.card := by simp [mul_comm]

end SimpleGraph
