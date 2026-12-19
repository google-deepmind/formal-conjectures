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

public import Mathlib.Algebra.Order.Archimedean.Real.Basic
public import Mathlib.Combinatorics.SimpleGraph.Acyclic
public import Mathlib.Combinatorics.SimpleGraph.Diam
public import FormalConjecturesForMathlib.Combinatorics.SimpleGraph.Independence

@[expose] public section

namespace SimpleGraph
variable {α : Type*} [Fintype α] [DecidableEq α]

open Finset List

/-- `Ls G` is the maximum number of leaves over all spanning trees of `G`.
It is defined to be `0` when `G` is not connected. -/
noncomputable def Ls (G : SimpleGraph α) [DecidableRel G.Adj] : ℝ :=
  open scoped Classical in
  letI spanningTrees := { T : Subgraph G | T.IsSpanning ∧ IsTree T.coe }
  letI leaves (T : Subgraph G) := T.verts.toFinset.filter (fun v => T.degree v = 1)
  letI num_leaves (T : Subgraph G) := (leaves T).card
  sSup (Set.image (fun T => (num_leaves T : ℝ)) spanningTrees)

omit [DecidableEq α] in
/-- Every spanning tree `T ≤ G` gives a lower bound on `Ls G` via its number of leaves. -/
lemma card_leaves_le_Ls {G T : SimpleGraph α} [DecidableRel G.Adj] [DecidableRel T.Adj]
    (hTG : T ≤ G) (hT : T.IsTree) :
    ((Finset.univ.filter fun v => T.degree v = 1).card : ℝ) ≤ Ls G := by
  classical
  unfold Ls
  let S : G.Subgraph :=
    { verts := Set.univ
      Adj := T.Adj
      adj_sub := fun h => hTG h
      edge_vert := fun _ => trivial
      symm := T.symm }
  have hS_iso : S.coe ≃g T :=
    { toFun := Subtype.val
      invFun := fun x => ⟨x, trivial⟩
      left_inv := fun ⟨_, _⟩ => rfl
      right_inv := fun _ => rfl
      map_rel_iff' := Iff.rfl }
  have hS_tree : IsTree S.coe :=
    ⟨hS_iso.connected_iff.mpr hT.connected, hS_iso.isAcyclic_iff.mpr hT.isAcyclic⟩
  refine le_csSup ?_ ⟨S, ⟨fun _ => trivial, hS_tree⟩, ?_⟩
  · refine ⟨(Fintype.card α : ℝ), ?_⟩
    rintro _ ⟨U, _, rfl⟩
    exact Nat.cast_le.mpr (Finset.card_le_univ _)
  · dsimp only
    congr 1
    have hdeg : ∀ (v : α) (inst : Fintype ↑(S.neighborSet v)),
        @Subgraph.degree _ _ S v inst = T.degree v := fun v inst => by
      rw [Subgraph.degree, ← SimpleGraph.card_neighborSet_eq_degree]
      exact @Fintype.card_congr _ _ inst _ (Equiv.setCongr rfl)
    refine Finset.card_bij (fun v _ => v) (fun v hv => ?_) (fun _ _ _ _ h => h) (fun v hv => ?_)
    · simp only [Finset.mem_filter, Finset.mem_univ, Set.mem_toFinset, true_and] at hv ⊢
      exact (hdeg v _).symm.trans hv.2
    · refine ⟨v, ?_, rfl⟩
      simp only [Finset.mem_filter, Finset.mem_univ, Set.mem_toFinset, true_and] at hv ⊢
      exact ⟨trivial, (hdeg v _).trans hv⟩

/-- A connected finite graph `G` admits a breadth-first spanning tree `T ≤ G` rooted at any vertex
`v₀`: every `u ≠ v₀` has a parent `p` adjacent in `T` with `G.dist v₀ p + 1 = G.dist v₀ u`, and
every `w ≠ v₀` attaining `G.eccent v₀` is a leaf of `T`. -/
lemma Connected.exists_bfs_spanningTree {G : SimpleGraph α} (h : G.Connected) (v₀ : α) :
    ∃ (T : SimpleGraph α) (_ : DecidableRel T.Adj),
      T ≤ G ∧ T.IsTree ∧
      (∀ u : α, u ≠ v₀ → ∃ p : α, T.Adj u p ∧ G.dist v₀ p + 1 = G.dist v₀ u) ∧
      (∀ w : α, w ≠ v₀ → (G.dist v₀ w : ℕ∞) = G.eccent v₀ → T.degree w = 1) := by
  classical
  have hpar_ex : ∀ u : α, u ≠ v₀ → ∃ p : α, G.Adj u p ∧ G.dist v₀ p + 1 = G.dist v₀ u := by
    intro u hu
    obtain ⟨w, hw⟩ := h.exists_walk_length_eq_dist v₀ u
    cases hrev : w.reverse with
    | nil => exact absurd rfl hu
    | @cons _ p _ hadj q =>
      have hlen : q.length + 1 = G.dist v₀ u := by
        have := congrArg Walk.length hrev; simp [hw] at this; omega
      have hle1 : G.dist v₀ p ≤ q.length := by simpa using G.dist_le q.reverse
      have hle2 : G.dist v₀ u ≤ G.dist v₀ p + 1 := by
        obtain ⟨q', hq'⟩ := h.exists_walk_length_eq_dist v₀ p
        exact (G.dist_le (q'.concat hadj.symm)).trans (by simp [hq'])
      exact ⟨p, hadj, by omega⟩
  let parent (u : α) : α := if hu : u = v₀ then v₀ else (hpar_ex u hu).choose
  have hpar_adj : ∀ {u}, u ≠ v₀ → G.Adj u (parent u) := fun hu => by
    simp only [parent, dif_neg hu]; exact (hpar_ex _ hu).choose_spec.1
  have hpar_dist : ∀ {u}, u ≠ v₀ → G.dist v₀ (parent u) + 1 = G.dist v₀ u := fun hu => by
    simp only [parent, dif_neg hu]; exact (hpar_ex _ hu).choose_spec.2
  let T : SimpleGraph α :=
    { Adj := fun x y => (x ≠ v₀ ∧ parent x = y) ∨ (y ≠ v₀ ∧ parent y = x)
      symm := ⟨fun _ _ => Or.symm⟩
      loopless := ⟨fun x hx => by
        rcases hx with ⟨h0, h1⟩ | ⟨h0, h1⟩ <;>
          have := hpar_dist h0 <;> rw [h1] at this <;> omega⟩ }
  have hTG : T ≤ G := fun x y hxy => by
    rcases hxy with ⟨h0, rfl⟩ | ⟨h0, rfl⟩
    · exact hpar_adj h0
    · exact (hpar_adj h0).symm
  have hT_reach : ∀ d u, G.dist v₀ u = d → T.Reachable u v₀ := by
    intro d; induction d with
    | zero =>
      intro u hu
      have : u = v₀ := (h.dist_eq_zero_iff.mp hu).symm
      subst this; exact Reachable.refl _
    | succ d ih =>
      intro u hu
      have hne : u ≠ v₀ := fun h0 => by subst h0; simp at hu
      exact (Adj.reachable (Or.inl ⟨hne, rfl⟩)).trans
        (ih (parent u) (by have := hpar_dist hne; omega))
  have : Nonempty α := ⟨v₀⟩
  have hT_conn : T.Connected :=
    ⟨fun x y => (hT_reach _ x rfl).trans (hT_reach _ y rfl).symm⟩
  have hT_acyc : T.IsAcyclic := by
    intro u c hc
    obtain ⟨z, hz_mem, hz_max⟩ := Finset.exists_max_image c.support.toFinset (G.dist v₀)
      ⟨u, List.mem_toFinset.mpr c.start_mem_support⟩
    have hz : z ∈ c.support := List.mem_toFinset.mp hz_mem
    have hcr := hc.rotate hz
    cases hrot : c.rotate z hz with
    | nil => exact hcr.ne_nil hrot
    | @cons _ x _ hzx p =>
      have hnd := hcr.edges_nodup
      rw [hrot, Walk.edges_cons, List.nodup_cons] at hnd
      cases hpr : p.reverse with
      | nil =>
        have hlen := hcr.three_le_length
        have h0 : p.length = 0 := by simpa [Walk.length_reverse] using congrArg Walk.length hpr
        rw [hrot, Walk.length_cons] at hlen; omega
      | @cons _ y _ hzy q =>
        have hmem_e : s(z, y) ∈ p.edges := by
          have : s(z, y) ∈ p.reverse.edges := by rw [hpr]; simp
          simpa [Walk.edges_reverse] using this
        have hxy : x ≠ y := fun heq => hnd.1 (heq ▸ hmem_e)
        have hx_le : G.dist v₀ x ≤ G.dist v₀ z := hz_max x (List.mem_toFinset.mpr <| by
          have : x ∈ (c.rotate z hz).support := by rw [hrot]; simp
          exact (Walk.mem_support_rotate_iff c z hz).mp this)
        have hy_le : G.dist v₀ y ≤ G.dist v₀ z := hz_max y (List.mem_toFinset.mpr <| by
          have : y ∈ p.support := by
            have : y ∈ p.reverse.support := by rw [hpr]; simp
            simpa [Walk.support_reverse] using this
          have : y ∈ (c.rotate z hz).support := by rw [hrot]; exact List.mem_cons_of_mem _ this
          exact (Walk.mem_support_rotate_iff c z hz).mp this)
        have hpx : parent z = x := by
          rcases hzx with ⟨_, rfl⟩ | ⟨h0, h1⟩
          · rfl
          · have := hpar_dist h0; rw [h1] at this; omega
        have hpy : parent z = y := by
          rcases hzy with ⟨_, rfl⟩ | ⟨h0, h1⟩
          · rfl
          · have := hpar_dist h0; rw [h1] at this; omega
        exact hxy (hpx.symm.trans hpy)
  refine ⟨T, inferInstance, hTG, ⟨hT_conn, hT_acyc⟩,
    fun u hu => ⟨parent u, Or.inl ⟨hu, rfl⟩, hpar_dist hu⟩, fun w hne hw_ecc => ?_⟩
  have hnb : T.neighborFinset w = {parent w} := by
    ext y
    simp only [mem_neighborFinset, Finset.mem_singleton]
    constructor
    · rintro (⟨_, rfl⟩ | ⟨hy0, hyw⟩)
      · rfl
      · exfalso
        have h2 := hpar_dist hy0; rw [hyw] at h2
        have h3 : (G.dist v₀ y : ℕ∞) ≤ G.dist v₀ w := by
          rw [hw_ecc, (h v₀ y).coe_dist_eq_edist]; exact G.edist_le_eccent
        have h4 : G.dist v₀ y ≤ G.dist v₀ w := by exact_mod_cast h3
        omega
    · rintro rfl; exact Or.inl ⟨hne, rfl⟩
  rw [← T.card_neighborFinset_eq_degree w, hnb, Finset.card_singleton]

omit [DecidableEq α] in
/-- Every pendant vertex of `G` is a leaf of any spanning tree `T ≤ G`. -/
lemma degree_eq_one_of_le_of_isTree {G T : SimpleGraph α} [DecidableRel G.Adj] [DecidableRel T.Adj]
    (hTG : T ≤ G) (hT : T.IsTree) {w : α} (h1 : G.degree w = 1) : T.degree w = 1 := by
  have hle : T.degree w ≤ 1 := h1 ▸ SimpleGraph.degree_le_of_le hTG
  obtain ⟨y, hy⟩ := Finset.card_pos.mp (by rw [G.card_neighborFinset_eq_degree w, h1]; decide)
  obtain ⟨_ | ⟨hadj, _⟩⟩ := hT.connected w y
  · exact absurd rfl ((G.mem_neighborFinset _ _).mp hy).ne
  · have : 0 < T.degree w := Finset.card_pos.mpr ⟨_, (T.mem_neighborFinset _ _).mpr hadj⟩
    omega

/-- Twice the number of internal edges in `S` is at most the square of the number of non-isolated
vertices of `G[S]`. -/
lemma two_mul_card_internalEdges_le_sq (G : SimpleGraph α) [DecidableRel G.Adj] (S : Finset α) :
    2 * (internalEdges G S).card ≤ (S.filter fun w => ∃ u ∈ S, G.Adj w u).card ^ 2 := by
  classical
  let R' := S.filter fun w => ∃ u ∈ S, G.Adj w u
  let H := G.induce (R' : Set α)
  have hsub : internalEdges G S ⊆ H.edgeFinset.image (Sym2.map Subtype.val) := by
    intro e he
    obtain ⟨heG, heS⟩ := Finset.mem_filter.mp he
    induction e using Sym2.ind with | _ a b =>
      have hadj : G.Adj a b := G.mem_edgeFinset.mp heG
      exact Finset.mem_image.mpr ⟨s(⟨a, Finset.mem_filter.mpr ⟨heS (by simp), b, heS (by simp),
        hadj⟩⟩, ⟨b, Finset.mem_filter.mpr ⟨heS (by simp), a, heS (by simp), hadj.symm⟩⟩),
        H.mem_edgeFinset.mpr hadj, rfl⟩
  calc 2 * (internalEdges G S).card
      ≤ 2 * H.edgeFinset.card :=
        Nat.mul_le_mul_left 2 ((Finset.card_le_card hsub).trans Finset.card_image_le)
    _ = ∑ x : R', H.degree x := H.sum_degrees_eq_twice_card_edges.symm
    _ ≤ ∑ _x : R', Fintype.card R' := Finset.sum_le_sum fun _ _ => Finset.card_le_univ _
    _ = R'.card ^ 2 := by simp [sq]

end SimpleGraph
