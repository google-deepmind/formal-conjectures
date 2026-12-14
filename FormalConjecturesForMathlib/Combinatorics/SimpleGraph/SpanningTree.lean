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
public import FormalConjecturesForMathlib.Combinatorics.SimpleGraph.VertexDistance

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
/-- Any spanning tree of `G` provides a lower bound on `Ls G` equal to its number of leaves. -/
theorem card_leaves_le_Ls (G : SimpleGraph α) [DecidableRel G.Adj]
    (T : SimpleGraph α) [DecidableRel T.Adj] (hle : T ≤ G) (hT : T.IsTree) :
    ((Finset.univ.filter fun v => T.degree v = 1).card : ℝ) ≤ Ls G := by
  unfold Ls
  dsimp only
  let S : Subgraph G :=
    { verts := Set.univ
      Adj := T.Adj
      adj_sub := fun h => hle h
      edge_vert := fun _ => Set.mem_univ _
      symm := T.symm }
  have hS_span : S.IsSpanning := fun _ => Set.mem_univ _
  let e : S.coe ≃g T :=
    { toEquiv := Equiv.Set.univ α
      map_rel_iff' := Iff.rfl }
  have hS_tree : IsTree S.coe := by
    have : Nonempty ↑S.verts := ⟨⟨hT.connected.nonempty.some, Set.mem_univ _⟩⟩
    refine ⟨⟨fun u v => ?_⟩, fun v c hc => hT.isAcyclic (c.map e.toHom) (hc.map e.injective)⟩
    obtain ⟨p⟩ := hT.connected u.val v.val
    exact ⟨p.map e.symm.toHom⟩
  have hdeg : ∀ (v : α) (inst : Fintype ↑(S.neighborSet v)),
      @Subgraph.degree _ _ S v inst = T.degree v := by
    intro v inst
    rw [Subgraph.degree, ← T.card_neighborFinset_eq_degree]
    refine Finset.card_bij (fun (w : ↑(S.neighborSet v)) _ => w.val) ?_
      (fun _ _ _ _ h => Subtype.ext h) ?_
    · intro w _
      exact (T.mem_neighborFinset v w.val).mpr w.prop
    · intro w hw
      have hTw : T.Adj v w := (T.mem_neighborFinset v w).mp hw
      exact ⟨⟨w, hTw⟩, Finset.mem_univ _, rfl⟩
  refine le_trans ?_ (le_csSup ?_ ⟨S, ⟨hS_span, hS_tree⟩, rfl⟩)
  · apply le_of_eq
    congr 1
    refine Finset.card_bij (fun v _ => v) ?_ (fun _ _ _ _ h => h) ?_
    · intro v hv
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hv
      have hmem : ∀ (inst : Fintype ↑S.verts), v ∈ @Set.toFinset _ S.verts inst :=
        fun _ => Set.mem_toFinset.mpr (Set.mem_univ v)
      refine Finset.mem_filter.mpr ⟨hmem _, ?_⟩
      rwa [hdeg v _]
    · intro v hv
      have hv' := (Finset.mem_filter.mp hv).2
      refine ⟨v, Finset.mem_filter.mpr ⟨Finset.mem_univ v, ?_⟩, rfl⟩
      rwa [← hdeg v _]
  · refine ⟨(Fintype.card α : ℝ), ?_⟩
    rintro _ ⟨T', _, rfl⟩
    exact Nat.cast_le.mpr (Finset.card_le_univ _)

omit [DecidableEq α] in
/-- Every connected finite graph admits a BFS parent spanning tree rooted at `r`: each `x ≠ r`
has a parent `parent x` adjacent in `G` with `G.dist r (parent x) + 1 = G.dist r x`, the root
keeps its full degree `G.degree r`, and every non-root vertex outside `parent` is a leaf. -/
theorem exists_bfs_spanning_tree (G : SimpleGraph α) [DecidableRel G.Adj]
    (hG : G.Connected) (r : α) :
    ∃ (T : SimpleGraph α) (_ : DecidableRel T.Adj) (parent : α → α),
      T ≤ G ∧ T.IsTree ∧
      (∀ x, x ≠ r → G.Adj x (parent x) ∧ G.dist r (parent x) + 1 = G.dist r x) ∧
      T.degree r = G.degree r ∧
      (∀ x, x ≠ r → (∀ y, y ≠ r → parent y ≠ x) → T.degree x = 1) := by
  classical
  have hpar_ex : ∀ x : α, x ≠ r → ∃ y : α, G.Adj x y ∧ G.dist r y + 1 = G.dist r x := by
    intro x hxr
    have hpos : 0 < G.dist r x := hG.pos_dist_of_ne (Ne.symm hxr)
    obtain ⟨p, hp⟩ := G.exists_walk_of_dist_ne_zero (Nat.ne_of_gt hpos)
    have hnil : ¬ p.Nil := Walk.not_nil_of_ne (Ne.symm hxr)
    refine ⟨p.penultimate, (p.adj_penultimate hnil).symm, ?_⟩
    have hle1 : G.dist r p.penultimate ≤ p.length - 1 := by
      have htake := G.dist_le (p.take (p.length - 1))
      rw [Walk.take_length, Nat.min_eq_left (Nat.sub_le _ _)] at htake
      exact htake
    have htri : G.dist r x ≤ G.dist r p.penultimate + G.dist p.penultimate x :=
      hG.dist_triangle
    have h1 : G.dist p.penultimate x = 1 :=
      G.dist_eq_one_iff_adj.mpr (p.adj_penultimate hnil)
    omega
  let parent : α → α := fun x =>
    if hx : x = r then r else Classical.choose (hpar_ex x hx)
  have hpar : ∀ x, x ≠ r → G.Adj x (parent x) ∧ G.dist r (parent x) + 1 = G.dist r x := by
    intro x hx
    simpa [parent, hx] using Classical.choose_spec (hpar_ex x hx)
  let T : SimpleGraph α :=
    { Adj := fun u v => (u ≠ r ∧ parent u = v) ∨ (v ≠ r ∧ parent v = u)
      symm := ⟨fun _ _ h => h.symm⟩
      loopless := ⟨fun v hv => by
        rcases hv with ⟨hvr, hEq⟩ | ⟨hvr, hEq⟩
        · have := (hpar v hvr).2; rw [hEq] at this; omega
        · have := (hpar v hvr).2; rw [hEq] at this; omega⟩ }
  have hle : T ≤ G := by
    intro u v huv
    rcases huv with ⟨hur, rfl⟩ | ⟨hvr, rfl⟩
    · exact (hpar u hur).1
    · exact ((hpar v hvr).1).symm
  have hreach_r : ∀ d x, G.dist r x = d → T.Reachable r x := by
    intro d
    induction d with
    | zero =>
      intro x hx
      rw [hG.dist_eq_zero_iff.mp hx]
    | succ d ih =>
      intro x hx
      have hxr : x ≠ r := by
        intro hEq; subst hEq; simp at hx
      have hpd : G.dist r (parent x) = d := by
        have := (hpar x hxr).2; omega
      have h1 : T.Reachable r (parent x) := ih (parent x) hpd
      have hadj : T.Adj (parent x) x := Or.inr ⟨hxr, rfl⟩
      exact h1.trans hadj.reachable
  have : Nonempty α := ⟨r⟩
  have hconn : T.Connected := ⟨fun u v => (hreach_r _ u rfl).symm.trans (hreach_r _ v rfl)⟩
  have hacyc : T.IsAcyclic := by
    intro v c hc
    have hsupp_ne : c.support.toFinset.Nonempty := ⟨v, List.mem_toFinset.mpr c.start_mem_support⟩
    obtain ⟨m, hm_mem, hm_max⟩ :=
      Finset.exists_max_image c.support.toFinset (G.dist r) hsupp_ne
    have hm_supp : m ∈ c.support := List.mem_toFinset.mp hm_mem
    let c' := c.rotate m hm_supp
    have hc' : c'.IsCycle := hc.rotate hm_supp
    have hlen : 3 ≤ c'.length := hc'.three_le_length
    have hnil : ¬ c'.Nil := fun hn => by
      have := Walk.length_eq_zero_iff.mpr hn; omega
    let a := c'.snd
    let b := c'.penultimate
    have hadj_a : T.Adj m a := c'.adj_snd hnil
    have hadj_b : T.Adj m b := (c'.adj_penultimate hnil).symm
    have ha_supp : a ∈ c.support :=
      (Walk.mem_support_rotate_iff c m hm_supp).mp (c'.getVert_mem_support 1)
    have hb_supp : b ∈ c.support :=
      (Walk.mem_support_rotate_iff c m hm_supp).mp
        (List.mem_of_mem_dropLast (Walk.penultimate_mem_dropLast_support hnil))
    have ha_le : G.dist r a ≤ G.dist r m := hm_max a (List.mem_toFinset.mpr ha_supp)
    have hb_le : G.dist r b ≤ G.dist r m := hm_max b (List.mem_toFinset.mpr hb_supp)
    have hma : m ≠ r ∧ parent m = a := by
      rcases hadj_a with h1 | ⟨har, hpa⟩
      · exact h1
      · have := (hpar a har).2; rw [hpa] at this; omega
    have hmb : m ≠ r ∧ parent m = b := by
      rcases hadj_b with h1 | ⟨hbr, hpb⟩
      · exact h1
      · have := (hpar b hbr).2; rw [hpb] at this; omega
    exact hc'.snd_ne_penultimate (hma.2.symm.trans hmb.2)
  have hdeg_r : T.degree r = G.degree r := by
    rw [← T.card_neighborFinset_eq_degree, ← G.card_neighborFinset_eq_degree]
    congr 1
    ext y
    simp only [mem_neighborFinset]
    constructor
    · exact fun h => hle h
    · intro hGry
      right
      have hyr : y ≠ r := (G.ne_of_adj hGry).symm
      refine ⟨hyr, ?_⟩
      have hd1 : G.dist r y = 1 := G.dist_eq_one_iff_adj.mpr hGry
      have hdp : G.dist r (parent y) = 0 := by have := (hpar y hyr).2; omega
      exact (hG.dist_eq_zero_iff.mp hdp).symm
  have hleaf : ∀ x, x ≠ r → (∀ y, y ≠ r → parent y ≠ x) → T.degree x = 1 := by
    intro x hxr hno
    rw [← T.card_neighborFinset_eq_degree]
    have hnf : T.neighborFinset x = {parent x} := by
      ext z
      simp only [mem_neighborFinset, Finset.mem_singleton]
      constructor
      · rintro (⟨_, hEq⟩ | ⟨hzr, hEq⟩)
        · exact hEq.symm
        · exact absurd hEq (hno z hzr)
      · rintro rfl
        exact Or.inl ⟨hxr, rfl⟩
    rw [hnf, Finset.card_singleton]
  exact ⟨T, inferInstance, parent, hle, ⟨hconn, hacyc⟩, hpar, hdeg_r, hleaf⟩

/-- For any vertex `w` of a connected finite graph `G`, `Ls G ≥ n - 2 * distEven G w + 1`. -/
theorem card_sub_two_mul_distEven_add_one_le_Ls (G : SimpleGraph α) [DecidableRel G.Adj]
    (hG : G.Connected) (w : α) :
    (Fintype.card α : ℝ) - 2 * (distEven G w : ℝ) + 1 ≤ Ls G := by
  classical
  obtain ⟨T, _, parent, hle, hT, hpar, _, hleaf⟩ := exists_bfs_spanning_tree G hG w
  let E := Finset.univ.filter fun x => Even (G.dist w x)
  let O := Finset.univ.filter fun x => ¬ Even (G.dist w x)
  let P := (E.erase w).image parent
  have hE_card : E.card = distEven G w := rfl
  have hw_mem : w ∈ E := by simp [E]
  have hEO : E.card + O.card = Fintype.card α := by
    rw [Finset.card_filter, Finset.card_filter, ← Finset.sum_add_distrib]
    trans ∑ _x : α, 1
    · refine Finset.sum_congr rfl fun x _ => ?_
      by_cases h : Even (G.dist w x) <;> simp [h]
    · simp
  have hP_sub : P ⊆ O := by
    intro y hy
    obtain ⟨x, hx, rfl⟩ := Finset.mem_image.mp hy
    have hxw : x ≠ w := (Finset.mem_erase.mp hx).1
    have hxE : Even (G.dist w x) := (Finset.mem_filter.mp (Finset.mem_erase.mp hx).2).2
    have hdp := (hpar x hxw).2
    refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩
    rw [← hdp, Nat.even_add_one] at hxE
    exact hxE
  have hP_le : P.card + 1 ≤ E.card := by
    have h1 : P.card ≤ (E.erase w).card := Finset.card_image_le
    have h2 : (E.erase w).card + 1 = E.card := Finset.card_erase_add_one hw_mem
    omega
  have hsub : O \ P ⊆ Finset.univ.filter fun y => T.degree y = 1 := by
    intro y hy
    obtain ⟨hyO, hyP⟩ := Finset.mem_sdiff.mp hy
    have hyOdd : ¬ Even (G.dist w y) := (Finset.mem_filter.mp hyO).2
    have hyw : y ≠ w := by
      intro hEq; subst hEq; exact hyOdd (by simp)
    refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, hleaf y hyw fun z hzw hEq => hyP ?_⟩
    refine Finset.mem_image.mpr ⟨z, Finset.mem_erase.mpr ⟨hzw, Finset.mem_filter.mpr
      ⟨Finset.mem_univ _, ?_⟩⟩, hEq⟩
    have hdp := (hpar z hzw).2
    rw [hEq] at hdp
    rw [← hdp, Nat.even_add_one]
    exact hyOdd
  have hsdiff : (O \ P).card + P.card = O.card := Finset.card_sdiff_add_card_eq_card hP_sub
  have hleaves : ((O \ P).card : ℝ) ≤ Ls G :=
    le_trans (by exact_mod_cast Finset.card_le_card hsub) (card_leaves_le_Ls G T hle hT)
  have hEO_r : (E.card : ℝ) + (O.card : ℝ) = (Fintype.card α : ℝ) := by exact_mod_cast hEO
  have hP_r : (P.card : ℝ) + 1 ≤ (E.card : ℝ) := by exact_mod_cast hP_le
  have hsdiff_r : ((O \ P).card : ℝ) + (P.card : ℝ) = (O.card : ℝ) := by exact_mod_cast hsdiff
  rw [← hE_card]
  linarith

/-- For any vertex `u` of a connected finite nontrivial graph `G`,
`Ls G ≥ 2 * distEven G u - n + 1`. -/
theorem two_mul_distEven_sub_card_add_one_le_Ls [Nontrivial α]
    (G : SimpleGraph α) [DecidableRel G.Adj] (hG : G.Connected) (u : α) :
    2 * (distEven G u : ℝ) - (Fintype.card α : ℝ) + 1 ≤ Ls G := by
  classical
  obtain ⟨T, _, parent, hle, hT, hpar, hdeg_u, hleaf⟩ := exists_bfs_spanning_tree G hG u
  let E := Finset.univ.filter fun x => Even (G.dist u x)
  let O := Finset.univ.filter fun x => ¬ Even (G.dist u x)
  let N₁ := G.neighborFinset u
  let P := O.image parent
  have hE_card : E.card = distEven G u := rfl
  have hEO : E.card + O.card = Fintype.card α := by
    rw [Finset.card_filter, Finset.card_filter, ← Finset.sum_add_distrib]
    trans ∑ _x : α, 1
    · refine Finset.sum_congr rfl fun x _ => ?_
      by_cases h : Even (G.dist u x) <;> simp [h]
    · simp
  have hN₁_card : N₁.card = G.degree u := G.card_neighborFinset_eq_degree u
  have hdeg_pos : 0 < G.degree u := hG.preconnected.degree_pos_of_nontrivial u
  have hN₁_sub : N₁ ⊆ O := by
    intro y hy
    have hadj : G.Adj u y := (G.mem_neighborFinset u y).mp hy
    refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩
    rw [G.dist_eq_one_iff_adj.mpr hadj]
    decide
  have hpar_N₁ : ∀ y ∈ N₁, parent y = u := by
    intro y hy
    have hadj : G.Adj u y := (G.mem_neighborFinset u y).mp hy
    have hyu : y ≠ u := (G.ne_of_adj hadj).symm
    have hdp := (hpar y hyu).2
    rw [G.dist_eq_one_iff_adj.mpr hadj] at hdp
    exact (hG.dist_eq_zero_iff.mp (by omega)).symm
  have hP_sub : P ⊆ E := by
    intro x hx
    obtain ⟨y, hy, rfl⟩ := Finset.mem_image.mp hx
    have hyOdd : ¬ Even (G.dist u y) := (Finset.mem_filter.mp hy).2
    have hyu : y ≠ u := by
      intro hEq; subst hEq; exact hyOdd (by simp)
    have hdp := (hpar y hyu).2
    refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩
    rw [← hdp, Nat.even_add_one] at hyOdd
    exact not_not.mp hyOdd
  have hu_P : u ∈ P := by
    have hne : N₁.Nonempty := Finset.card_pos.mp (by omega)
    obtain ⟨y, hy⟩ := hne
    exact Finset.mem_image.mpr ⟨y, hN₁_sub hy, hpar_N₁ y hy⟩
  have hP_bound : P.card + N₁.card ≤ O.card + 1 := by
    have hsub_P : P ⊆ insert u ((O \ N₁).image parent) := by
      intro x hx
      obtain ⟨y, hy, rfl⟩ := Finset.mem_image.mp hx
      by_cases hyN : y ∈ N₁
      · rw [hpar_N₁ y hyN]; exact Finset.mem_insert_self _ _
      · exact Finset.mem_insert_of_mem
          (Finset.mem_image.mpr ⟨y, Finset.mem_sdiff.mpr ⟨hy, hyN⟩, rfl⟩)
    have h1 : P.card ≤ ((O \ N₁).image parent).card + 1 :=
      (Finset.card_le_card hsub_P).trans (Finset.card_insert_le _ _)
    have h2 : ((O \ N₁).image parent).card ≤ (O \ N₁).card := Finset.card_image_le
    have h3 : (O \ N₁).card + N₁.card = O.card := Finset.card_sdiff_add_card_eq_card hN₁_sub
    omega
  have hsub : E \ P ⊆ Finset.univ.filter fun x => T.degree x = 1 := by
    intro x hx
    obtain ⟨hxE, hxP⟩ := Finset.mem_sdiff.mp hx
    have hxEven : Even (G.dist u x) := (Finset.mem_filter.mp hxE).2
    have hxu : x ≠ u := fun hEq => hxP (hEq ▸ hu_P)
    refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, hleaf x hxu fun y hyu hEq => hxP ?_⟩
    refine Finset.mem_image.mpr ⟨y, Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩, hEq⟩
    have hdp := (hpar y hyu).2
    rw [hEq] at hdp
    rw [← hdp, Nat.even_add_one]
    exact not_not.mpr hxEven
  have hsdiff : (E \ P).card + P.card = E.card := Finset.card_sdiff_add_card_eq_card hP_sub
  have hEO_r : (E.card : ℝ) + (O.card : ℝ) = (Fintype.card α : ℝ) := by exact_mod_cast hEO
  have hsdiff_r : ((E \ P).card : ℝ) + (P.card : ℝ) = (E.card : ℝ) := by exact_mod_cast hsdiff
  by_cases hdeg1 : G.degree u = 1
  · have hu_leaf : u ∈ Finset.univ.filter fun x => T.degree x = 1 := by
      simp [hdeg_u, hdeg1]
    have hsub' : insert u (E \ P) ⊆ Finset.univ.filter fun x => T.degree x = 1 :=
      Finset.insert_subset_iff.mpr ⟨hu_leaf, hsub⟩
    have hu_not : u ∉ E \ P := fun h => (Finset.mem_sdiff.mp h).2 hu_P
    have hcard' : (E \ P).card + 1 ≤ (Finset.univ.filter fun x => T.degree x = 1).card := by
      simpa [Finset.card_insert_of_notMem hu_not] using Finset.card_le_card hsub'
    have hleaves : ((E \ P).card : ℝ) + 1 ≤ Ls G :=
      le_trans (by exact_mod_cast hcard') (card_leaves_le_Ls G T hle hT)
    have hP_le_O : (P.card : ℝ) ≤ (O.card : ℝ) := by exact_mod_cast (by omega : P.card ≤ O.card)
    rw [← hE_card]
    linarith
  · have hleaves : ((E \ P).card : ℝ) ≤ Ls G :=
      le_trans (by exact_mod_cast Finset.card_le_card hsub) (card_leaves_le_Ls G T hle hT)
    have hP_le_O : (P.card : ℝ) + 1 ≤ (O.card : ℝ) := by
      exact_mod_cast (by omega : P.card + 1 ≤ O.card)
    rw [← hE_card]
    linarith

end SimpleGraph
