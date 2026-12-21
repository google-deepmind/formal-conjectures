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
public import Mathlib.Combinatorics.SimpleGraph.Acyclic
public import Mathlib.Combinatorics.SimpleGraph.Connectivity.Subgraph
public import Mathlib.Combinatorics.SimpleGraph.Clique
public import Mathlib.Tactic
public import FormalConjecturesForMathlib.Combinatorics.SimpleGraph.Degrees
public import FormalConjecturesForMathlib.Combinatorics.SimpleGraph.Induced
public import FormalConjecturesForMathlib.Combinatorics.SimpleGraph.SpanningTree

/-!
# Written on the Wall II - Conjecture 177

*Reference:*
[E. DeLaVina, Written on the Wall II, Conjectures of Graffiti.pc](https://www.uhd.edu/academics/sciences/mathematics-statistics/wowii/index.html)

The register (last updated 2 December 2026) lists this conjecture as open. A proof was submitted on
20 November 2026 and has not been reviewed.
-/

@[expose] public section

namespace WOW177
open SimpleGraph

variable {V : Type*} [Fintype V] [Nontrivial V]
variable (G : SimpleGraph V)

/-- A connected dominating set gives a spanning tree in which every vertex
outside the set is a leaf. -/
theorem spanningTree_of_connected_dominating (S : Set V)
    (hS : (G.induce S).Connected)
    (hd : ∀ x ∉ S, ∃ y ∈ S, G.Adj x y) :
    ∃ T : SimpleGraph V, T ≤ G ∧ T.IsTree ∧
      ∀ x ∉ S, by
        classical
        exact T.degree x = 1 := by
  classical
  let p (x : V) : V := if hx : x ∈ S then x else (hd x hx).choose
  have hp (x : V) : p x ∈ S := by
    by_cases hx : x ∈ S
    · simpa [p, hx] using hx
    · simpa [p, hx] using (hd x hx).choose_spec.1
  have hpa (x : V) (hx : x ∉ S) : G.Adj x (p x) := by
    simpa [p, hx] using (hd x hx).choose_spec.2
  let H : SimpleGraph V :=
    { Adj := fun u v => G.Adj u v ∧
        ((u ∈ S ∧ v ∈ S) ∨ (u ∉ S ∧ p u = v) ∨ (v ∉ S ∧ p v = u))
      symm := by
        constructor
        intro u v huv
        rcases huv with ⟨ha, h | h | h⟩
        · exact ⟨ha.symm, Or.inl ⟨h.2, h.1⟩⟩
        · exact ⟨ha.symm, Or.inr (Or.inr h)⟩
        · exact ⟨ha.symm, Or.inr (Or.inl h)⟩
      loopless := ⟨fun _ h => (G.loopless.irrefl _) h.1⟩ }
  have hHG : H ≤ G := fun _ _ h => h.1
  let j : G.induce S →g H :=
    { toFun := Subtype.val
      map_rel' := fun {u v} h => ⟨h, Or.inl ⟨u.property, v.property⟩⟩ }
  have hr (x : V) : H.Reachable x (p x) := by
    by_cases hx : x ∈ S
    · simpa [p, hx] using (SimpleGraph.Reachable.refl (G := H) x)
    · have h : H.Adj x (p x) := ⟨hpa x hx, Or.inr (Or.inl ⟨hx, rfl⟩)⟩
      exact h.reachable
  have hh : H.Connected := by
    refine ⟨?_⟩
    intro u v
    exact (hr u).trans
      (((hS ⟨p u, hp u⟩ ⟨p v, hp v⟩).map j).trans (hr v).symm)
  obtain ⟨T, hTH, hT⟩ := hh.exists_isTree_le
  refine ⟨T, hTH.trans hHG, hT, ?_⟩
  intro x hx
  have hu (y : V) (hy : T.Adj x y) : y = p x := by
    rcases hTH hy with ⟨_, h | h | h⟩
    · exact (hx h.1).elim
    · exact h.2.symm
    · exact (hx (h.2 ▸ hp y)).elim
  have hsmall : T.neighborFinset x ⊆ {p x} := by
    intro y hy
    exact Finset.mem_singleton.mpr (hu y ((T.mem_neighborFinset x y).mp hy))
  have hle := Finset.card_le_card hsmall
  rw [Finset.card_singleton, T.card_neighborFinset_eq_degree] at hle
  have hlt := hT.connected.preconnected.degree_pos_of_nontrivial x
  omega

variable [DecidableEq V]

/-- The spine remains connected and every reserve vertex has an edge to it. -/
structure Reserve (S R : Finset V) : Prop where
  connected : (G.induce (S : Set V)).Connected
  disjoint : Disjoint S R
  adjacent : ∀ x ∈ R, ∃ y ∈ S, G.Adj x y

private theorem connected_insert (S : Finset V)
    (h : (G.induce (S : Set V)).Connected) {u v : V}
    (hu : u ∈ S) (huv : G.Adj u v) :
    (G.induce (↑(insert v S) : Set V)).Connected := by
  have hs : (G.induce ({v} : Set V)).Preconnected := by
    intro a b
    have hab : a = b := Subsingleton.elim _ _
    subst b
    exact SimpleGraph.Reachable.refl a
  have he : (↑(insert v S) : Set V) = (S : Set V) ∪ {v} := by
    ext x
    simp [or_comm]
  rw [he]
  exact G.connected_induce_union h.preconnected hs (show u ∈ (S : Set V) from hu)
      (show v ∈ ({v} : Set V) by simp) huv

/-- Promote a covered vertex into the spine. -/
theorem promote {S R : Finset V} (h : Reserve G S R)
    {u : V} (hu : u ∈ S ∪ R) : Reserve G (insert u S) (R.erase u) := by
  classical
  constructor
  · rcases Finset.mem_union.mp hu with hs | hr
    · rw [Finset.insert_eq_of_mem hs]
      exact h.connected
    · obtain ⟨x, hx, ha⟩ := h.adjacent u hr
      exact connected_insert G S h.connected hx ha.symm
  · rw [Finset.disjoint_left]
    intro x hx hy
    rcases Finset.mem_insert.mp hx with rfl | hx
    · exact (Finset.mem_erase.mp hy).1 rfl
    · exact (Finset.disjoint_left.mp h.disjoint) hx (Finset.mem_of_mem_erase hy)
  · intro x hx
    obtain ⟨y, hy, ha⟩ := h.adjacent x (Finset.mem_of_mem_erase hx)
    exact ⟨y, Finset.mem_insert_of_mem hy, ha⟩

/-- Cross an edge from the covered region, moving a reserve forward if needed. -/
theorem advance {S R : Finset V} (h : Reserve G S R) {u v : V}
    (hu : u ∈ S ∪ R) (hv : v ∉ S ∪ R) (ha : G.Adj u v) :
    Reserve G (insert u S) (insert v (R.erase u)) ∧
      R.card ≤ (insert v (R.erase u)).card ∧
      (insert u S) ∪ (insert v (R.erase u)) = insert v (S ∪ R) := by
  classical
  have hP := promote G h hu
  have huv : v ≠ u := by
    rintro rfl
    exact hv hu
  refine ⟨⟨hP.connected, ?_, ?_⟩, ?_, ?_⟩
  · rw [Finset.disjoint_left]
    intro z hz hz'
    rcases Finset.mem_insert.mp hz' with rfl | hz'
    · rcases Finset.mem_insert.mp hz with hvu | hvs
      · exact huv hvu
      · exact hv (Finset.mem_union_left R hvs)
    · exact (Finset.disjoint_left.mp hP.disjoint) hz hz'
  · intro z hz
    rcases Finset.mem_insert.mp hz with rfl | hz
    · exact ⟨u, Finset.mem_insert_self _ _, ha.symm⟩
    · exact hP.adjacent z hz
  · rw [Finset.card_insert_of_notMem (fun hv' => hv
      (Finset.mem_union_right S (Finset.mem_of_mem_erase hv')))]
    by_cases hur : u ∈ R
    · rw [Finset.card_erase_add_one hur]
    · simp [Finset.erase_eq_of_notMem hur]
  · ext z
    simp only [Finset.mem_union, Finset.mem_insert, Finset.mem_erase] at *
    by_cases hz : z = u
    · subst z
      tauto
    · tauto

/-- If every vertex outside the spine has at least one neighbor in it,
the reserve vertices and unused independent vertices can all be leaves.
The spanning tree statement is the main graph-to-tree bridge. -/
theorem finish {S R : Finset V} (h : Reserve G S R)
    (hd : ∀ x ∉ S ∪ R, ∃ y ∈ S, G.Adj x y) :
    ∃ T : SimpleGraph V, T ≤ G ∧ T.IsTree ∧
      ∀ x ∉ (S : Set V), by
        classical
        exact T.degree x = 1 := by
  apply spanningTree_of_connected_dominating G (S : Set V) h.connected
  intro x hx
  by_cases hr : x ∈ R
  · exact h.adjacent x hr
  · exact hd x (by simpa [hx, hr])

section Components

variable {K : Type*} [DecidableEq K]

private def touched (C W : Finset V) (k : V → K) :=
  (W ∩ C).image k

private theorem touched_mono {C W W' : Finset V} (k : V → K) (h : W ⊆ W') :
    touched C W k ⊆ touched C W' k := by
  apply Finset.image_subset_image
  intro x hx
  exact Finset.mem_inter.mpr ⟨h (Finset.mem_inter.mp hx).1, (Finset.mem_inter.mp hx).2⟩

private theorem touched_insert_of_mem {C W : Finset V} (k : V → K) {v : V}
    (hv : v ∈ C) :
    touched C (insert v W) k = insert (k v) (touched C W k) := by
  unfold touched
  rw [← Finset.image_insert]
  congr 1
  ext x
  by_cases h : x = v
  · subst x
    simp [hv]
  · simp [h]

private theorem cost_insert (S C : Finset V) (v : V) :
    ((insert v S) \ C).card ≤ (S \ C).card + if v ∈ C then 0 else 1 := by
  by_cases hv : v ∈ C
  · have h : (insert v S) \ C = S \ C := by
      ext x
      by_cases he : x = v
      · subst x
        simp [hv]
      · simp [he]
    simp [hv, h]
  · have h : (insert v S) \ C = insert v (S \ C) := by
      ext x
      by_cases he : x = v
      · subst x
        simp [hv]
      · simp [he]
    rw [h, if_neg hv]
    by_cases hs : v ∈ S \ C
    · rw [Finset.insert_eq_of_mem hs]
      omega
    · rw [Finset.card_insert_of_notMem hs]

omit [Nontrivial V] [Fintype V] [DecidableEq V] in
private theorem stable_reachable {W : V → Prop}
    (hs : ∀ {x y : V}, G.Adj x y → W x → W y)
    {u v : V} (h : G.Reachable u v) (hu : W u) : W v := by
  rw [SimpleGraph.reachable_iff_reflTransGen] at h
  induction h with
  | refl => exact hu
  | tail _ hadj ih => exact hs hadj ih

private theorem find_connector (C W : Finset V) (hc : G.Connected)
    (hind : ∀ {x y : V}, x ∉ C → y ∉ C → ¬G.Adj x y)
    (hclosed : ∀ {x y : V}, x ∈ C → y ∈ C → x ∈ W → G.Adj x y → y ∈ W)
    {u v : V} (hu : u ∈ C) (huW : u ∈ W) (hv : v ∈ C) (hvW : v ∉ W) :
    ∃ x ∈ W ∩ C, ∃ y ∉ C, ∃ z ∈ C, z ∉ W ∧ G.Adj x y ∧ G.Adj y z := by
  by_contra H
  let D : V → Prop := fun t =>
    if t ∈ C then t ∈ W else ∃ x ∈ W ∩ C, G.Adj x t
  have hD {x y : V} (ha : G.Adj x y) (hx : D x) : D y := by
    by_cases hxC : x ∈ C <;> by_cases hyC : y ∈ C
    · have hxW : x ∈ W := by simpa [D, hxC] using hx
      simpa [D, hyC] using hclosed hxC hyC hxW ha
    · have hxW : x ∈ W := by simpa [D, hxC] using hx
      simpa [D, hyC] using
        (show ∃ z ∈ W ∩ C, G.Adj z y from ⟨x, Finset.mem_inter.mpr ⟨hxW,hxC⟩, ha⟩)
    · have hx' : ∃ z ∈ W ∩ C, G.Adj z x := by simpa [D, hxC] using hx
      obtain ⟨z,hz,hza⟩ := hx'
      have hyW : y ∈ W := by
        by_contra hn
        exact H ⟨z,hz,x,hxC,y,hyC,hn,hza,ha⟩
      simpa [D, hyC] using hyW
    · exact (hind hxC hyC ha).elim
  have hdu : D u := by simpa [D, hu] using huW
  have hdv := stable_reachable G (W := D) (@hD) (hc u v) hdu
  exact hvW (by simpa [D, hv] using hdv)

private theorem advance_via (C : Finset V) {S R : Finset V} (h : Reserve G S R)
    (hRC : R ⊆ C) {u y v : V} (hu : u ∈ (S ∪ R) ∩ C)
    (hy : y ∉ C) (hv : v ∈ C) (hvW : v ∉ S ∪ R)
    (huy : G.Adj u y) (hyv : G.Adj y v) :
    ∃ S' R', Reserve G S' R' ∧ R' ⊆ C ∧ R.card ≤ R'.card ∧
      (S ∪ R) ⊆ S' ∪ R' ∧ v ∈ S' ∪ R' ∧ S ⊆ S' ∧
      (S' \ C).card ≤ (S \ C).card + 1 := by
  classical
  obtain ⟨huW, huC⟩ := Finset.mem_inter.mp hu
  by_cases hyW : y ∈ S ∪ R
  · have hyS : y ∈ S := (Finset.mem_union.mp hyW).resolve_right (fun hh => hy (hRC hh))
    obtain ⟨hn, hk, he⟩ := advance G h hyW hvW hyv
    refine ⟨_, _, hn, ?_, hk, ?_, ?_, Finset.subset_insert _ _, ?_⟩
    · intro x hx
      rcases Finset.mem_insert.mp hx with rfl | hx
      · exact hv
      · exact hRC (Finset.mem_of_mem_erase hx)
    · rw [he]
      exact Finset.subset_insert _ _
    · rw [he]
      exact Finset.mem_insert_self _ _
    · rw [Finset.insert_eq_of_mem hyS]
      omega
  · obtain ⟨h₁,k₁,e₁⟩ := advance G h huW hyW huy
    have hy' : y ∈ insert u S ∪ insert y (R.erase u) := by rw [e₁]; simp
    have hv' : v ∉ insert u S ∪ insert y (R.erase u) := by
      rw [e₁]
      intro ha
      rcases Finset.mem_insert.mp ha with he | ha
      · exact hy (he ▸ hv)
      · exact hvW ha
    obtain ⟨h₂,k₂,e₂⟩ := advance G h₁ hy' hv' hyv
    refine ⟨_, _, h₂, ?_, k₁.trans k₂, ?_, ?_, (Finset.subset_insert _ _).trans (Finset.subset_insert _ _), ?_⟩
    · intro x hx
      rcases Finset.mem_insert.mp hx with rfl | hx
      · exact hv
      · obtain ⟨hne, hx₁⟩ := Finset.mem_erase.mp hx
        exact hRC (Finset.mem_of_mem_erase ((Finset.mem_insert.mp hx₁).resolve_left hne))
    · rw [e₂,e₁]
      exact (Finset.subset_insert _ _).trans (Finset.subset_insert _ _)
    · rw [e₂]
      exact Finset.mem_insert_self _ _
    · have ha₁ := cost_insert S C u
      have ha₂ := cost_insert (insert u S) C y
      simp [huC] at ha₁
      simp [hy] at ha₂
      omega

/-- Grow a seeded spine to meet all of C, at a cost of at most one connector
per newly encountered component of the complement. -/
theorem cover_components (C : Finset V) (k : V → K)
    (hconn : G.Connected)
    (hind : ∀ {x y : V}, x ∉ C → y ∉ C → ¬G.Adj x y)
    (hk : ∀ {x y : V} (hx : x ∈ C) (hy : y ∈ C), k x = k y →
      (G.induce (C : Set V)).Reachable ⟨x,hx⟩ ⟨y,hy⟩)
    {S₀ R₀ : Finset V} (h₀ : Reserve G S₀ R₀) (hR₀ : R₀ ⊆ C)
    (hseed : ((S₀ ∪ R₀) ∩ C).Nonempty) :
    ∃ S R, Reserve G S R ∧ R ⊆ C ∧ R₀.card ≤ R.card ∧ C ⊆ S ∪ R ∧ S₀ ⊆ S ∧
      (S \ C).card + (touched C (S₀ ∪ R₀) k).card ≤
        (S₀ \ C).card + (C.image k).card := by
  classical
  let t₀ := (touched C (S₀ ∪ R₀) k).card
  let c₀ := (S₀ \ C).card
  let Good (p : Finset V × Finset V) : Prop :=
    Reserve G p.1 p.2 ∧ p.2 ⊆ C ∧ R₀.card ≤ p.2.card ∧
    S₀ ∪ R₀ ⊆ p.1 ∪ p.2 ∧ S₀ ⊆ p.1 ∧
    (p.1 \ C).card + t₀ ≤ c₀ + (touched C (p.1 ∪ p.2) k).card
  let states : Finset (Finset V × Finset V) := Finset.univ.filter Good
  have hm (p : Finset V × Finset V) : p ∈ states ↔ Good p := by simp [states]
  have hinit : (S₀,R₀) ∈ states := (hm _).2 ⟨h₀,hR₀,le_rfl,le_rfl,le_rfl,le_rfl⟩
  obtain ⟨⟨S,R⟩,hSR,hmax⟩ := states.exists_max_image (fun p => (p.1 ∪ p.2).card) ⟨_,hinit⟩
  obtain ⟨h,hRC,hR,hcover,hmono,hcost⟩ := (hm _).1 hSR
  dsimp only at h hRC hR hcover hmono hcost
  let W := S ∪ R
  have noGrowth (S' R' : Finset V) (hg : Good (S',R'))
      (hsub : W ⊆ S' ∪ R') {z : V} (hz : z ∈ S' ∪ R') (hzW : z ∉ W) : False := by
    have hstrict : W ⊂ S' ∪ R' := lt_of_le_of_ne hsub (fun he => hzW (he.symm ▸ hz))
    exact (not_lt_of_ge (hmax _ ((hm _).2 hg))) (Finset.card_lt_card hstrict)
  have hclosed {x y : V} (hx : x ∈ C) (hy : y ∈ C) (hxW : x ∈ W) (ha : G.Adj x y) :
      y ∈ W := by
    by_contra hyW
    obtain ⟨hn,hr,he⟩ := advance G h hxW hyW ha
    let S' := insert x S
    let R' := insert y (R.erase x)
    have hsub : W ⊆ S' ∪ R' := by rw [show S' ∪ R' = insert y W from he]; exact Finset.subset_insert _ _
    have hcard := Finset.card_le_card (touched_mono k (C := C) hsub)
    have hcost' := cost_insert S C x
    simp [hx] at hcost'
    apply noGrowth S' R' _ hsub _ hyW
    · refine ⟨hn,?_,hR.trans hr,hcover.trans hsub,hmono.trans (Finset.subset_insert _ _),?_⟩
      · intro z hz
        rcases Finset.mem_insert.mp hz with rfl | hz
        · exact hy
        · exact hRC (Finset.mem_of_mem_erase hz)
      · change (S' \ C).card + t₀ ≤ c₀ + (touched C (S' ∪ R') k).card
        change (S \ C).card + t₀ ≤ c₀ + (touched C W k).card at hcost
        change (S' \ C).card ≤ (S \ C).card at hcost'
        omega
    · rw [show S' ∪ R' = insert y W from he]
      exact Finset.mem_insert_self _ _
  have hall : C ⊆ W := by
    intro v hv
    by_contra hvW
    obtain ⟨u,hu⟩ := hseed
    obtain ⟨hu₀,huC⟩ := Finset.mem_inter.mp hu
    obtain ⟨x,hx,y,hy,z,hz,hzW,hxy,hyz⟩ :=
      find_connector G C W hconn (@hind) (@hclosed) huC (hcover hu₀) hv hvW
    obtain ⟨S',R',hn,hrC,hr,hsub,hza,hSsub,hcost'⟩ :=
      advance_via G C h hRC hx hy hz hzW hxy hyz
    have hnew : k z ∉ touched C W k := by
      intro hin
      obtain ⟨w,hw,hkz⟩ := Finset.mem_image.mp hin
      obtain ⟨hwW,hwC⟩ := Finset.mem_inter.mp hw
      have hh : ∀ {a b : (C : Set V)}, (G.induce (C : Set V)).Adj a b →
          (a : V) ∈ W → (b : V) ∈ W := fun {a b} hab ha =>
        hclosed a.property b.property ha hab
      exact hzW (stable_reachable (G.induce (C : Set V)) (@hh) (hk hwC hz hkz) hwW)
    have hsubset : insert z W ⊆ S' ∪ R' := by
      intro a ha
      rcases Finset.mem_insert.mp ha with rfl | ha
      · exact hza
      · exact hsub ha
    have hi := Finset.card_le_card (touched_mono k (C := C) hsubset)
    rw [touched_insert_of_mem k hz, Finset.card_insert_of_notMem hnew] at hi
    apply noGrowth S' R' _ hsub hza hzW
    refine ⟨hn,hrC,hR.trans hr,hcover.trans hsub,hmono.trans hSsub,?_⟩
    change (S' \ C).card + t₀ ≤ c₀ + (touched C (S' ∪ R') k).card
    change (S \ C).card + t₀ ≤ c₀ + (touched C W k).card at hcost
    omega
  refine ⟨S,R,h,hRC,hR,hall,hmono,?_⟩
  have hcard : (touched C W k).card ≤ (C.image k).card :=
    Finset.card_le_card (Finset.image_subset_image Finset.inter_subset_right)
  change (S \ C).card + t₀ ≤ c₀ + (touched C W k).card at hcost
  omega

end Components

section Finish

variable [DecidableRel G.Adj]

private theorem trim {S R B : Finset V} (h : Reserve G S R) (hB : B ⊆ R) :
    ∃ S', Reserve G S' B ∧ S' ∪ B = S ∪ R ∧ S ⊆ S' := by
  classical
  induction R using Finset.strongInduction generalizing S with
  | H R ih =>
    by_cases he : B = R
    · subst B
      exact ⟨S,h,rfl,le_rfl⟩
    · obtain ⟨u,hu,hub⟩ :=
        Finset.exists_mem_notMem_of_card_lt_card (Finset.card_lt_card (lt_of_le_of_ne hB he))
      have hP := promote G h (Finset.mem_union_right S hu)
      have hsub : B ⊆ R.erase u := by
        intro x hx
        exact Finset.mem_erase.mpr ⟨fun he => hub (he ▸ hx), hB hx⟩
      obtain ⟨S', hs, he', hle⟩ := ih (R.erase u) (Finset.erase_ssubset hu) hP hsub
      have he'' : insert u S ∪ R.erase u = S ∪ R := by
        ext x
        by_cases he : x = u
        · subst x
          simp [hu]
        · simp [he]
      exact ⟨S',hs,he'.trans he'', fun x hx => hle (Finset.mem_insert_of_mem hx)⟩

noncomputable def leafCount (T : SimpleGraph V) : ℕ := by
  classical
  exact (Finset.univ.filter fun v : V => T.degree v = 1).card

private theorem finish_count (C : Finset V) {S R : Finset V} (h : Reserve G S R)
    (hRC : R ⊆ C) (hall : C ⊆ S ∪ R)
    (hd : ∀ x ∉ S ∪ R, ∃ y ∈ S, G.Adj x y) :
    ∃ T : SimpleGraph V, T ≤ G ∧ T.IsTree ∧
      (Finset.univ \ C).card + R.card ≤ leafCount T + (S \ C).card := by
  classical
  obtain ⟨T,hTG,hT,hout⟩ := finish G h hd
  let A : Finset V := Finset.univ \ C
  have hdisj : Disjoint (A \ S) R := by
    rw [Finset.disjoint_left]
    intro x hx hr
    exact (Finset.mem_sdiff.mp (Finset.mem_sdiff.mp hx).1).2 (hRC hr)
  have hL : (A \ S) ∪ R ⊆ Finset.univ.filter (fun v : V => T.degree v = 1) := by
    intro x hx
    apply Finset.mem_filter.mpr
    refine ⟨Finset.mem_univ _, hout _ ?_⟩
    rcases Finset.mem_union.mp hx with hx | hx
    · exact (Finset.mem_sdiff.mp hx).2
    · exact fun hs => (Finset.disjoint_left.mp h.disjoint) hs hx
  have hcard := Finset.card_le_card hL
  rw [Finset.card_union_of_disjoint hdisj] at hcard
  change (A \ S).card + R.card ≤ leafCount T at hcard
  have hpart := Finset.card_sdiff_add_card_inter A S
  have he : A ∩ S = S \ C := by ext x; simp [A, and_comm]
  rw [he] at hpart
  exact ⟨T,hTG,hT, by change A.card + R.card ≤ _; omega⟩

private theorem finish_with_budget (C : Finset V) {S R : Finset V}
    (h : Reserve G S R) (hRC : R ⊆ C) (hall : C ⊆ S ∪ R)
    {B : Finset V} (hB : B ⊆ R)
    (hd : ∀ x ∉ C, x ∉ S → ∃ y ∈ C, y ∉ B ∧ G.Adj x y) :
    ∃ T : SimpleGraph V, T ≤ G ∧ T.IsTree ∧
      (Finset.univ \ C).card + B.card ≤ leafCount T + (S \ C).card := by
  classical
  obtain ⟨S',hs,he,hsub⟩ := trim G h hB
  have hcost : S' \ C = S \ C := by
    ext x
    have he' : x ∈ S' ∪ B ↔ x ∈ S ∪ R := by rw [he]
    by_cases hx : x ∈ C
    · simp [hx]
    · have hxr : x ∉ R := fun h => hx (hRC h)
      have hxb : x ∉ B := fun h => hxr (hB h)
      simpa [hxr,hxb,hx] using he'
  have hall' : C ⊆ S' ∪ B := he.symm ▸ hall
  have hd' (x : V) (hx : x ∉ S' ∪ B) : ∃ y ∈ S', G.Adj x y := by
    have hxC : x ∉ C := fun hxC => hx (hall' hxC)
    have hxS : x ∉ S := fun hxS => hx (Finset.mem_union_left _ (hsub hxS))
    obtain ⟨y,hy,hyB,hay⟩ := hd x hxC hxS
    exact ⟨y,(Finset.mem_union.mp (hall' hy)).resolve_right hyB,hay⟩
  obtain ⟨T,hTG,hT,hn⟩ := finish_count G C hs (hB.trans hRC) hall' hd'
  rw [hcost] at hn
  exact ⟨T,hTG,hT,hn⟩

private theorem find_free (B : Finset V) (x : V) (hdeg : B.card < G.degree x) :
    ∃ y, y ∉ B ∧ G.Adj x y := by
  classical
  have hn : B.card < (G.neighborFinset x).card := by
    rwa [G.card_neighborFinset_eq_degree]
  obtain ⟨y,hy,hb⟩ := Finset.exists_mem_notMem_of_card_lt_card hn
  exact ⟨y,hb,(G.mem_neighborFinset x y).mp hy⟩

private def seedRes (C F : Finset V) : Finset V :=
  C.filter fun v => v ∉ F ∧ ∃ w ∈ F, G.Adj v w

private theorem seed_mem {C F : Finset V} {v : V} (hv : v ∈ C)
    {w : V} (hw : w ∈ F) (ha : G.Adj v w) :
    v ∈ F ∪ seedRes G C F := by
  classical
  by_cases hm : v ∈ F
  · exact Finset.mem_union_left _ hm
  · exact Finset.mem_union_right _ (Finset.mem_filter.mpr ⟨hv,hm,w,hw,ha⟩)

private theorem seed_prop (C F : Finset V) (hF : (G.induce (F : Set V)).Connected) :
    Reserve G F (seedRes G C F) ∧ seedRes G C F ⊆ C := by
  classical
  refine ⟨⟨hF,?_,?_⟩,Finset.filter_subset _ _⟩
  · rw [Finset.disjoint_left]
    exact fun x hx hr => (Finset.mem_filter.mp hr).2.1 hx
  · intro x hx
    exact (Finset.mem_filter.mp hx).2.2

private theorem connected_single (w : V) :
    (G.induce (↑({w} : Finset V) : Set V)).Connected := by
  classical
  rw [Finset.coe_singleton]
  letI : Nonempty ({w} : Set V) := ⟨⟨w,by simp⟩⟩
  exact ⟨SimpleGraph.Preconnected.of_subsingleton⟩

/-- Choose one vertex in each component, possibly prescribing one representative. -/
private theorem indep_representatives {K : Type*} [DecidableEq K]
    (C : Finset V) (k : V → K)
    (hclass : ∀ {a b : V}, a ∈ C → b ∈ C → G.Adj a b → k a = k b)
    (p : V) :
    ∃ I : Finset V, I ⊆ C ∧ G.IsIndepSet (I : Set V) ∧
      I.card = (C.image k).card ∧ (p ∈ C → p ∈ I) ∧
      ∀ a b, a ∈ I → b ∈ I → k a = k b → a = b := by
  classical
  let D := C.image k
  have hex (j : D) : ∃ a ∈ C, k a = (j : K) := Finset.mem_image.mp j.property
  let f (j : D) : V := if p ∈ C ∧ k p = (j : K) then p else (hex j).choose
  have hf (j : D) : f j ∈ C ∧ k (f j) = (j : K) := by
    by_cases hn : p ∈ C ∧ k p = (j : K)
    · simpa [f,hn] using hn
    · simpa [f,hn] using (hex j).choose_spec
  have hinj : Function.Injective f := by
    intro a b hab
    apply Subtype.ext
    rw [← (hf a).2, ← (hf b).2, hab]
  let I := D.attach.image f
  refine ⟨I,?_,?_,?_,?_,?_⟩
  · intro u hu
    obtain ⟨i,_,rfl⟩ := Finset.mem_image.mp hu
    exact (hf i).1
  · intro u hu v hv hne ha
    obtain ⟨i,_,rfl⟩ := Finset.mem_image.mp hu
    obtain ⟨j,_,rfl⟩ := Finset.mem_image.mp hv
    have hij : i = j := Subtype.ext ((hf i).2.symm.trans
      ((hclass (hf i).1 (hf j).1 ha).trans (hf j).2))
    exact hne (congrArg f hij)
  · rw [Finset.card_image_of_injective _ hinj,Finset.card_attach]
  · intro hp
    let j : D := ⟨k p, Finset.mem_image.mpr ⟨p,hp,rfl⟩⟩
    exact Finset.mem_image.mpr ⟨j,Finset.mem_attach _ _,by simp [f,j,hp]⟩
  · intro a b ha hb he
    obtain ⟨i,_,rfl⟩ := Finset.mem_image.mp ha
    obtain ⟨j,_,rfl⟩ := Finset.mem_image.mp hb
    exact congrArg f (Subtype.ext ((hf i).2.symm.trans (he.trans (hf j).2)))

end Finish

section Strong

variable [DecidableRel G.Adj]
variable {K : Type*} [DecidableEq K]

private theorem finish_seed (C : Finset V) (k : V → K)
    (hconn : G.Connected)
    (hind : ∀ {x y : V}, x ∉ C → y ∉ C → ¬G.Adj x y)
    (hk : ∀ {x y : V} (hx : x ∈ C) (hy : y ∈ C), k x = k y →
      (G.induce (C : Set V)).Reachable ⟨x,hx⟩ ⟨y,hy⟩)
    {z q : V} (hq : q ∈ C) (hqz : G.Adj z q)
    {s : ℕ} (hs : 0 < s)
    (hdeg : ∀ x ∉ C, x ≠ z → s ≤ G.degree x)
    {F : Finset V} (hF : (G.induce (F : Set V)).Connected)
    (hseed : ((F ∪ seedRes G C F) ∩ C).Nonempty)
    (hsize : s - 1 ≤ (seedRes G C F).card)
    (hsafe : z ∈ F ∨ q ∈ F ∨ s ≤ (seedRes G C F).card)
    {m : ℕ}
    (hbudget : (F \ C).card + (C.image k).card + 1 ≤
      m + (touched C (F ∪ seedRes G C F) k).card) :
    ∃ T : SimpleGraph V, T ≤ G ∧ T.IsTree ∧
      (Finset.univ \ C).card + s ≤ leafCount T + m := by
  have ⟨hf,hrf⟩ := seed_prop G C F hF
  obtain ⟨S,R,h,hRC,hR,hall,hFS,hcost⟩ := cover_components G C k hconn (@hind) (@hk) hf hrf hseed
  classical
  have htrim : ∃ B ⊆ R, B.card = s - 1 ∧ (z ∉ S → q ∉ B) := by
    by_cases hz : z ∈ S
    · obtain ⟨B,hB,hbc⟩ := Finset.exists_subset_card_eq (hsize.trans hR)
      exact ⟨B,hB,hbc,fun hh => (hh hz).elim⟩
    · by_cases hqr : q ∈ R
      · have hsR : s ≤ R.card := by
          rcases hsafe with hzF | hqF | hn
          · exact (hz (hFS hzF)).elim
          · exact ((Finset.disjoint_left.mp h.disjoint) (hFS hqF) hqr).elim
          · exact hn.trans hR
        obtain ⟨B,hB,hbc⟩ := Finset.exists_subset_card_eq
          (show s - 1 ≤ (R.erase q).card by rw [Finset.card_erase_of_mem hqr]; omega)
        exact ⟨B,hB.trans (Finset.erase_subset _ _),hbc,
          fun _ hqB => (Finset.mem_erase.mp (hB hqB)).1 rfl⟩
      · obtain ⟨B,hB,hbc⟩ := Finset.exists_subset_card_eq (hsize.trans hR)
        exact ⟨B,hB,hbc,fun _ hh => hqr (hB hh)⟩
  obtain ⟨B,hB,hBc,hqB⟩ := htrim
  have hd (x : V) (hxC : x ∉ C) (hx : x ∉ S) : ∃ y ∈ C, y ∉ B ∧ G.Adj x y := by
    by_cases hxz : x = z
    · subst x
      exact ⟨q,hq,hqB hx,hqz⟩
    · obtain ⟨y,hy,ha⟩ := find_free G B x (by have := hdeg x hxC hxz; omega)
      by_cases hyC : y ∈ C
      · exact ⟨y,hyC,hy,ha⟩
      · exact (hind hxC hyC ha).elim
  obtain ⟨T,hTG,hT,hn⟩ := finish_with_budget G C h hRC hall hB hd
  exact ⟨T,hTG,hT,by omega⟩

private theorem pair_le {U : Finset K} {a b : K} (ha : a ∈ U) (hb : b ∈ U) (hne : a ≠ b) :
    2 ≤ U.card := by
  have hh : ({a,b} : Finset K) ⊆ U := by
    intro c hc
    rcases Finset.mem_insert.mp hc with rfl | hc
    · exact ha
    · simpa using (show c = b from Finset.mem_singleton.mp hc) ▸ hb
  simpa [hne] using Finset.card_le_card hh

private theorem positive_touch (C W : Finset V) (k : V → K) {v : V}
    (hv : v ∈ W ∩ C) : 1 ≤ (touched C W k).card :=
  Finset.card_pos.mpr ⟨k v,Finset.mem_image.mpr ⟨v,hv,rfl⟩⟩

private theorem full_touch (C W : Finset V) (k : V → K)
    (h : ∀ v ∈ C, ∃ w ∈ W ∩ C, k w = k v) :
    touched C W k = C.image k := by
  apply Finset.Subset.antisymm
  · exact Finset.image_subset_image Finset.inter_subset_right
  · intro j hj
    obtain ⟨v,hv,rfl⟩ := Finset.mem_image.mp hj
    obtain ⟨w,hw,hk⟩ := h v hv
    exact Finset.mem_image.mpr ⟨w,hw,hk⟩

private theorem star_res (C : Finset V)
    (hind : ∀ {x y : V}, x ∉ C → y ∉ C → ¬G.Adj x y)
    {x : V} (hx : x ∉ C) :
    seedRes G C {x} = G.neighborFinset x := by
  classical
  ext a
  constructor
  · intro ha
    obtain ⟨_,_,u,hu,hau⟩ := Finset.mem_filter.mp ha
    have he : u = x := Finset.mem_singleton.mp hu
    exact (G.mem_neighborFinset x a).mpr ((he ▸ hau).symm)
  · intro ha
    have ha' := (G.mem_neighborFinset x a).mp ha
    have hc : a ∈ C := by
      by_contra hh
      exact hind hx hh ha'
    exact Finset.mem_filter.mpr ⟨hc,by simp [show a ≠ x from fun he => hx (he ▸ hc)],
      x,by simp,ha'.symm⟩

/-- Every graph has a spanning tree and a complementary independent set
whose combined size meets the strengthened leaf bound. -/
private theorem strong_with_classes (C : Finset V) (k : V → K)
    (hconn : G.Connected)
    (hind : ∀ {x y : V}, x ∉ C → y ∉ C → ¬G.Adj x y)
    (hk : ∀ {x y : V} (hx : x ∈ C) (hy : y ∈ C), k x = k y →
      (G.induce (C : Set V)).Reachable ⟨x,hx⟩ ⟨y,hy⟩)
    (hclass : ∀ {a b : V}, a ∈ C → b ∈ C → G.Adj a b → k a = k b)
    {z x : V} (hz : z ∉ C) (hx : x ∉ C) (hxz : x ≠ z)
    {s : ℕ} (hs : 0 < s) (hdeg : ∀ x ∉ C, x ≠ z → s ≤ G.degree x) :
    ∃ (T : SimpleGraph V) (I : Finset V),
      T ≤ G ∧ T.IsTree ∧ I ⊆ C ∧ G.IsIndepSet (I : Set V) ∧
      (Finset.univ \ C).card + s ≤ leafCount T + I.card := by
  classical
  obtain ⟨q,hzq⟩ := hconn.preconnected.exists_adj_of_nontrivial z
  have hq : q ∈ C := by by_contra hn; exact hind hz hn hzq
  obtain ⟨p,hxp⟩ := hconn.preconnected.exists_adj_of_nontrivial x
  have hp : p ∈ C := by by_contra hn; exact hind hx hn hxp
  let D := C.image k
  have hqD : k q ∈ D := Finset.mem_image.mpr ⟨q,hq,rfl⟩
  have hD : 0 < D.card := Finset.card_pos.mpr ⟨_,hqD⟩
  obtain ⟨I₀,hI₀C,hI₀,hI₀card,_,_⟩ := indep_representatives G C k (@hclass) q
  have hI₀card' : I₀.card = D.card := hI₀card
  let Target : Prop := ∃ (T : SimpleGraph V) (I : Finset V),
    T ≤ G ∧ T.IsTree ∧ I ⊆ C ∧ G.IsIndepSet (I : Set V) ∧
      (Finset.univ \ C).card + s ≤ leafCount T + I.card
  have runSeed (F : Finset V) (hF : (G.induce (F : Set V)).Connected)
      (hseed : ((F ∪ seedRes G C F) ∩ C).Nonempty)
      (hsize : s-1 ≤ (seedRes G C F).card)
      (hsafe : z ∈ F ∨ q ∈ F ∨ s ≤ (seedRes G C F).card)
      (I : Finset V) (hIC : I ⊆ C) (hI : G.IsIndepSet (I : Set V))
      (hbudget : (F \ C).card + D.card + 1 ≤ I.card +
        (touched C (F ∪ seedRes G C F) k).card) : Target := by
    obtain ⟨T,hTG,hT,hh⟩ :=
      finish_seed G C k hconn (@hind) (@hk) hq hzq hs hdeg hF hseed hsize hsafe hbudget
    exact ⟨T,I,hTG,hT,hIC,hI,hh⟩
  have runStar (v a : V) (hv : v ∉ C) (hvz : v ≠ z) (ha : a ∈ C) (hva : G.Adj v a)
      (I : Finset V) (hIC : I ⊆ C) (hI : G.IsIndepSet (I : Set V))
      (hbudget : D.card + 2 ≤ I.card +
        (touched C ({v} ∪ seedRes G C {v}) k).card) : Target := by
    have hsize : s ≤ (seedRes G C {v}).card := by
      rw [star_res G C (@hind) hv, G.card_neighborFinset_eq_degree]
      exact hdeg v hv hvz
    have cost : (({v} : Finset V) \ C).card = 1 := by
      have he : ({v} : Finset V) \ C = {v} := by ext a; simp; rintro rfl; exact hv
      rw [he,Finset.card_singleton]
    exact runSeed {v} (connected_single G v)
      ⟨a,Finset.mem_inter.mpr ⟨seed_mem G ha (Finset.mem_singleton_self v) hva.symm,ha⟩⟩
      (by omega) (Or.inr (Or.inr hsize)) I hIC hI (by omega)
  by_cases hs1 : s = 1
  · have ht := positive_touch C ({q} ∪ seedRes G C {q}) k
        (Finset.mem_inter.mpr ⟨Finset.mem_union_left _ (Finset.mem_singleton_self q),hq⟩)
    have hcost : (({q} : Finset V) \ C).card = 0 := by
      have he : ({q} : Finset V) \ C = ∅ := by ext a; simp; rintro rfl; exact hq
      rw [he,Finset.card_empty]
    exact runSeed {q} (connected_single G q)
      ⟨q,Finset.mem_inter.mpr ⟨Finset.mem_union_left _ (Finset.mem_singleton_self q),hq⟩⟩
      (by omega) (Or.inr (Or.inl (by simp))) I₀ hI₀C hI₀ (by omega)
  by_cases hm : ∃ v ∉ C, v ≠ z ∧ ∃ a ∈ C, ∃ b ∈ C, G.Adj v a ∧ G.Adj v b ∧ k a ≠ k b
  · obtain ⟨v,hv,hvz,a,ha,b,hb,hva,hvb,hneq⟩ := hm
    let W := ({v} : Finset V) ∪ seedRes G C {v}
    have ha' : k a ∈ touched C W k := Finset.mem_image.mpr
      ⟨a,Finset.mem_inter.mpr ⟨seed_mem G ha (by simp) hva.symm,ha⟩,rfl⟩
    have hb' : k b ∈ touched C W k := Finset.mem_image.mpr
      ⟨b,Finset.mem_inter.mpr ⟨seed_mem G hb (by simp) hvb.symm,hb⟩,rfl⟩
    have ht := pair_le ha' hb' hneq
    exact runStar v a hv hvz ha hva I₀ hI₀C hI₀ (by change _ ≤ I₀.card + (touched C W k).card; omega)
  have hsingle {v a b : V} (hv : v ∉ C) (hvz : v ≠ z) (ha : a ∈ C) (hb : b ∈ C)
      (hva : G.Adj v a) (hvb : G.Adj v b) : k a = k b := by
    by_contra hn
    exact hm ⟨v,hv,hvz,a,ha,b,hb,hva,hvb,hn⟩
  by_cases hnc : ∃ a ∈ C, ∃ b ∈ C, a ≠ b ∧ k a = k b ∧ ¬G.Adj a b
  · obtain ⟨a,ha,b,hb,hab,he,hnab⟩ := hnc
    obtain ⟨J,hJC,hJ,hJcard,haJ,hinj⟩ := indep_representatives G C k (@hclass) a
    have haJ' := haJ ha
    have hbJ : b ∉ J := fun h => hab (hinj a b haJ' h he)
    have hI : G.IsIndepSet ((insert b J : Finset V) : Set V) := by
      intro u hu v hv huv ha'
      change u ∈ insert b J at hu
      change v ∈ insert b J at hv
      rcases Finset.mem_insert.mp hu with hU | hu <;> rcases Finset.mem_insert.mp hv with hV | hv
      · exact huv (hU.trans hV.symm)
      · subst u
        have he' := hclass hb (hJC hv) ha'
        have haeq := hinj a v haJ' hv (he.trans he')
        exact hnab (haeq ▸ ha'.symm)
      · subst v
        have he' := hclass (hJC hu) hb ha'
        have haeq := hinj a u haJ' hu (he.trans he'.symm)
        exact hnab (haeq ▸ ha')
      · exact hJ hu hv huv ha'
    have hIC : insert b J ⊆ C := by
      intro u hu
      rcases Finset.mem_insert.mp hu with rfl | hu
      · exact hb
      · exact hJC hu
    have hcard : (insert b J).card = D.card + 1 := by rw [Finset.card_insert_of_notMem hbJ,hJcard]
    have ht := positive_touch C ({x} ∪ seedRes G C {x}) k
      (Finset.mem_inter.mpr ⟨seed_mem G hp (Finset.mem_singleton_self x) hxp.symm,hp⟩)
    exact runStar x p hx hxz hp hxp (insert b J) hIC hI (by omega)
  have hclique {a b : V} (ha : a ∈ C) (hb : b ∈ C) (hne : a ≠ b) (he : k a = k b) :
      G.Adj a b := by
    by_contra hn
    exact hnc ⟨a,ha,b,hb,hne,he,hn⟩
  have reserve_large {F : Finset V} {w : V} (hw : w ∈ C) (hwF : w ∈ F)
      (hFF : ∀ v ∈ F, v ∈ C → v = w) (hwp : k w = k p) :
      s-1 ≤ (seedRes G C F).card := by
    let N := G.neighborFinset x
    have hsz : s ≤ N.card := by rw [G.card_neighborFinset_eq_degree]; exact hdeg x hx hxz
    have hErase : s-1 ≤ (N.erase w).card := by
      by_cases hm : w ∈ N
      · rw [Finset.card_erase_of_mem hm]; omega
      · rw [Finset.erase_eq_of_notMem hm]; omega
    apply hErase.trans (Finset.card_le_card ?_)
    intro v hv
    obtain ⟨hvw,hvN⟩ := Finset.mem_erase.mp hv
    have hxv := (G.mem_neighborFinset x v).mp hvN
    have hvC : v ∈ C := by by_contra hn; exact hind hx hn hxv
    have hvp := hsingle hx hxz hvC hp hxv hxp
    exact Finset.mem_filter.mpr ⟨hvC,fun hf => hvw (hFF v hf hvC),
      w,hwF,hclique hvC hw hvw (hvp.trans hwp.symm)⟩
  by_cases hD1 : D.card = 1
  · have hall (v : V) (hv : v ∈ C) : k v = k q := by
      by_contra hn
      have ht : 2 ≤ D.card := pair_le (Finset.mem_image.mpr ⟨v,hv,rfl⟩ : k v ∈ D) hqD hn
      omega
    have hF : (G.induce (↑({q} : Finset V) : Set V)).Connected := connected_single G q
    have hsize := reserve_large hq (Finset.mem_singleton_self q)
      (fun v hv _ => Finset.mem_singleton.mp hv) (hall p hp).symm
    have ht := positive_touch C ({q} ∪ seedRes G C {q}) k
      (Finset.mem_inter.mpr ⟨Finset.mem_union_left _ (Finset.mem_singleton_self q),hq⟩)
    have hcost : (({q} : Finset V) \ C).card = 0 := by
      have he : ({q} : Finset V) \ C = ∅ := by ext a; simp; rintro rfl; exact hq
      rw [he,Finset.card_empty]
    exact runSeed {q} hF
      ⟨q,Finset.mem_inter.mpr ⟨Finset.mem_union_left _ (Finset.mem_singleton_self q),hq⟩⟩
      hsize (Or.inr (Or.inl (by simp))) I₀ hI₀C hI₀ (by omega)
  have hhit (v : V) (hv : v ∈ C) : ∃ w ∈ C, k w = k v ∧ G.Adj z w := by
    let W := C.filter (fun w => k w = k v)
    have hlt : ({k v} : Finset K).card < D.card := by simp; omega
    obtain ⟨j,hj,hjn⟩ := Finset.exists_mem_notMem_of_card_lt_card hlt
    obtain ⟨b,hb,hkb⟩ := Finset.mem_image.mp hj
    have hbW : b ∉ W := fun hh => hjn (Finset.mem_singleton.mpr (hkb.symm.trans (Finset.mem_filter.mp hh).2))
    have hvW : v ∈ W := Finset.mem_filter.mpr ⟨hv,rfl⟩
    have hclosed {u w : V} (hu : u ∈ C) (hw : w ∈ C) (huW : u ∈ W) (ha : G.Adj u w) :
        w ∈ W := Finset.mem_filter.mpr ⟨hw,(hclass hu hw ha).symm.trans (Finset.mem_filter.mp huW).2⟩
    obtain ⟨u,hu,y,hy,b',hb',hb'W,huy,hyb'⟩ :=
      find_connector G C W hconn (@hind) (@hclosed) hv hvW hb hbW
    obtain ⟨huW,huC⟩ := Finset.mem_inter.mp hu
    by_cases hyz : y = z
    · subst y
      exact ⟨u,huC,(Finset.mem_filter.mp huW).2,huy.symm⟩
    · have he := hsingle hy hyz huC hb' huy.symm hyb'
      exact (hb'W (Finset.mem_filter.mpr ⟨hb',he.symm.trans (Finset.mem_filter.mp huW).2⟩)).elim
  obtain ⟨w,hw,hwp,hzw⟩ := hhit p hp
  let F : Finset V := {w,z}
  have hF : (G.induce (F : Set V)).Connected :=
    connected_insert G {z} (connected_single G z) (Finset.mem_singleton_self z) hzw
  have hwF : w ∈ F := Finset.mem_insert_self _ _
  have hzF : z ∈ F := Finset.mem_insert_of_mem (Finset.mem_singleton_self z)
  have hsize := reserve_large hw hwF (by
    intro v hv hvC
    rcases Finset.mem_insert.mp hv with h | h
    · exact h
    · exact (hz ((Finset.mem_singleton.mp h) ▸ hvC)).elim) hwp
  have ht : touched C (F ∪ seedRes G C F) k = D := by
    apply full_touch
    intro v hv
    obtain ⟨a,ha,he,hza⟩ := hhit v hv
    exact ⟨a,Finset.mem_inter.mpr ⟨seed_mem G ha hzF hza.symm,ha⟩,he⟩
  have he : F \ C = {z} := by
    ext a
    simp only [F,Finset.mem_sdiff,Finset.mem_insert,Finset.mem_singleton]
    constructor
    · rintro ⟨rfl | h,hn⟩
      · exact (hn hw).elim
      · exact h
    · rintro rfl
      exact ⟨Or.inr rfl,hz⟩
  have hcost : (F \ C).card = 1 := by rw [he, Finset.card_singleton]
  exact runSeed F hF
    ⟨w,Finset.mem_inter.mpr ⟨Finset.mem_union_left _ hwF,hw⟩⟩
    hsize (Or.inl hzF) I₀ hI₀C hI₀ (by rw [ht]; omega)


/-- Strengthening of WOWII #177: for any independent set A of at least two
vertices, use the second-smallest degree within A rather than within all V.
The hypothesis on s encodes a lower bound for that second-smallest degree. -/
theorem strengthened177 (A : Finset V) (hA : G.IsIndepSet (A : Set V))
    (hcard : 2 ≤ A.card) (hconn : G.Connected) (z : V) (hz : z ∈ A)
    (s : ℕ) (hs : 0 < s) (hsdeg : ∀ x ∈ A, x ≠ z → s ≤ G.degree x) :
    ∃ T : SimpleGraph V, T ≤ G ∧ T.IsTree ∧
      A.card + s ≤ leafCount T + (G.induce ((A : Set V)ᶜ)).indepNum := by
  classical
  let C := Finset.univ \ A
  have hc (v : V) : v ∈ C ↔ v ∉ A := by simp [C]
  have hz' : z ∉ C := fun hh => (hc z).1 hh hz
  have hind {u v : V} (hu : u ∉ C) (hv : v ∉ C) : ¬G.Adj u v := by
    have hu' : u ∈ A := by by_contra hm; exact hu ((hc u).2 hm)
    have hv' : v ∈ A := by by_contra hm; exact hv ((hc v).2 hm)
    intro ha
    exact (hA hu' hv' (G.ne_of_adj ha)) ha
  obtain ⟨x,hx,hxz'⟩ := Finset.exists_mem_notMem_of_card_lt_card
    (show ({z} : Finset V).card < A.card by simp; omega)
  have hxz : x ≠ z := fun he => hxz' (Finset.mem_singleton.mpr he)
  have hx' : x ∉ C := fun hh => (hc x).1 hh hx
  have hd (v : V) (hv : v ∉ C) (hne : v ≠ z) : s ≤ G.degree v :=
    hsdeg v (by by_contra hm; exact hv ((hc v).2 hm)) hne
  obtain ⟨p,hzp⟩ := hconn.preconnected.exists_adj_of_nontrivial z
  have hp : p ∈ C := by by_contra hn; exact hind hz' hn hzp
  let H := G.induce (C : Set V)
  let k (v : V) := if hv : v ∈ C then H.connectedComponentMk ⟨v,hv⟩ else H.connectedComponentMk ⟨p,hp⟩
  have hk {u v : V} (hu : u ∈ C) (hv : v ∈ C) (hh : k u = k v) :
      H.Reachable ⟨u,hu⟩ ⟨v,hv⟩ := by
    apply SimpleGraph.ConnectedComponent.eq.mp
    simpa [k,hu,hv] using hh
  have hclass {u v : V} (hu : u ∈ C) (hv : v ∈ C) (ha : G.Adj u v) : k u = k v := by
    have hh : H.Adj ⟨u,hu⟩ ⟨v,hv⟩ := ha
    simpa [k,hu,hv] using (SimpleGraph.ConnectedComponent.connectedComponentMk_eq_of_adj hh)
  obtain ⟨T,I,hTG,hT,hIC,hI,hn⟩ :=
    strong_with_classes G C k hconn (@hind) (@hk) (@hclass) hz' hx' hxz hs hd
  let e : I ↪ (C : Set V) :=
    ⟨fun a => ⟨a,hIC a.property⟩,fun a b hab => Subtype.ext (congrArg (fun y : (C : Set V) => (y : V)) hab)⟩
  let J : Finset (C : Set V) := I.attach.map e
  have hJ : H.IsIndepSet (J : Set (C : Set V)) := by
    intro u hu v hv hne hadj
    obtain ⟨a,_,rfl⟩ := Finset.mem_map.mp hu
    obtain ⟨b,_,rfl⟩ := Finset.mem_map.mp hv
    have hne' : (a : V) ≠ (b : V) := fun hh => hne (Subtype.ext hh)
    exact hI a.property b.property hne' hadj
  have hJcard : J.card = I.card := by simp [J]
  have hIα := hJ.card_le_indepNum (t := J)
  rw [hJcard] at hIα
  have he : (Finset.univ \ C) = A := by ext v; simp [C]
  have hC : (C : Set V) = (A : Set V)ᶜ := by ext v; simp [C]
  rw [he] at hn
  rw [← hC]
  exact ⟨T,hTG,hT,by change A.card + s ≤ leafCount T + H.indepNum; omega⟩

end Strong

end WOW177





namespace WOW177
open SimpleGraph

variable {V : Type*} [Fintype V] [DecidableEq V] [Nontrivial V]
variable (G : SimpleGraph V) [DecidableRel G.Adj]

private theorem sigma_data (hG : G.Connected) :
    0 < G.secondSmallestDegree ∧
    G.secondSmallestDegree + 1 ≤ Fintype.card V ∧
    ∃ z : V, ∀ x : V, x ≠ z → G.secondSmallestDegree ≤ G.degree x := by
  classical
  let ds := G.degreeSequence
  have hlen : 2 ≤ ds.length := by
    simpa [ds, SimpleGraph.degreeSequence] using Nat.succ_le_of_lt (Fintype.one_lt_card (α := V))
  obtain ⟨a,b,t,he⟩ : ∃ a b t, ds = a :: b :: t := by
    cases h : ds with
    | nil => simp [h] at hlen
    | cons a l =>
      cases h' : l with
      | nil => simp [h,h'] at hlen
      | cons b t => exact ⟨a,b,t,rfl⟩
  have hσ : G.secondSmallestDegree = b := by simp [SimpleGraph.secondSmallestDegree, ← show ds = G.degreeSequence from rfl, he]
  have hsort : ds.Pairwise (· ≤ ·) := by simp [ds, SimpleGraph.degreeSequence]
  have hb : b ∈ ds := by simp [he]
  have hbm : b ∈ Finset.univ.val.map (fun v : V => G.degree v) := by
    simpa [ds,SimpleGraph.degreeSequence] using hb
  obtain ⟨u,_,hu⟩ := Multiset.mem_map.mp hbm
  have hdu := hG.preconnected.degree_pos_of_nontrivial u
  have hsub : G.neighborFinset u ⊆ Finset.univ.erase u := by
    intro v hv
    refine Finset.mem_erase.mpr ⟨?_,Finset.mem_univ _⟩
    intro he
    subst v
    exact G.notMem_neighborFinset_self u hv
  have hdu' := Finset.card_le_card hsub
  rw [G.card_neighborFinset_eq_degree,Finset.card_erase_of_mem (Finset.mem_univ u), Finset.card_univ] at hdu'
  have hn : 2 ≤ Fintype.card V := Fintype.one_lt_card
  refine ⟨by omega, by omega, ?_⟩
  let low : Finset V := Finset.univ.filter (fun v : V => G.degree v < b)
  have ht : ∀ d ∈ t, b ≤ d := by
    rw [he,List.pairwise_cons,List.pairwise_cons] at hsort
    exact hsort.2.1
  have htf : t.filter (fun d => decide (d < b)) = [] := by
    apply List.filter_eq_nil_iff.mpr
    intro d hd
    simp [not_lt_of_ge (ht d hd)]
  have hfd : (ds.filter (fun d => decide (d < b))).length ≤ 1 := by
    rw [he]
    by_cases ha : a < b <;> simp [ha,htf]
  have hms : (ds : Multiset ℕ) = Finset.univ.val.map (fun v : V => G.degree v) := by simp [ds,SimpleGraph.degreeSequence]
  have hcount : low.card ≤ 1 := by
    have hmc : (Multiset.filter (fun d => d < b) (ds : Multiset ℕ)).card ≤ 1 := by
      simpa only [Multiset.filter_coe,Multiset.coe_card] using hfd
    rw [hms,Multiset.filter_map,Multiset.card_map] at hmc
    simpa only [Function.comp_def,← Finset.filter_val,Finset.card_val] using hmc
  by_cases hl : low.Nonempty
  · obtain ⟨v,hv⟩ := hl
    refine ⟨v,?_⟩
    intro x hx
    rw [hσ]
    by_contra hh
    have hxlow : x ∈ low := Finset.mem_filter.mpr ⟨Finset.mem_univ _,lt_of_not_ge hh⟩
    have ht : 1 < low.card := Finset.one_lt_card.mpr ⟨x,hxlow,v,hv,hx⟩
    omega
  · refine ⟨u,?_⟩
    intro x _
    rw [hσ]
    by_contra hh
    exact hl ⟨x,Finset.mem_filter.mpr ⟨Finset.mem_univ _,lt_of_not_ge hh⟩⟩

private theorem leaves_le_Ls {T : SimpleGraph V} (hTG : T ≤ G) (hT : T.IsTree) :
    (leafCount T : ℝ) ≤ G.Ls := by
  classical
  let U := SimpleGraph.toSubgraph T hTG
  have hU : U.IsSpanning := SimpleGraph.Subgraph.isSpanning_iff.mpr rfl
  let i : U.coe ≃g T :=
    { toEquiv := ⟨Subtype.val,fun x => ⟨x,Set.mem_univ _⟩,fun _ => rfl,fun _ => rfl⟩
      map_rel_iff' := Iff.rfl }
  have ht : U.coe.IsTree := i.isTree_iff.mpr hT
  unfold SimpleGraph.Ls
  apply le_csSup
  · refine ⟨Fintype.card V,?_⟩
    rintro r ⟨W,_,rfl⟩
    change ((W.verts.toFinset.filter fun v => W.degree v = 1).card : ℝ) ≤ (Fintype.card V : ℝ)
    exact_mod_cast (Finset.card_le_univ (W.verts.toFinset.filter fun v => W.degree v = 1))
  · refine ⟨U,⟨hU,ht⟩,?_⟩
    change ((U.verts.toFinset.filter fun v => U.degree v = 1).card : ℝ) = (leafCount T : ℝ)
    have he : U.verts.toFinset = (Finset.univ : Finset V) := by simp [U]
    simp [he,U,leafCount,SimpleGraph.degree_toSubgraph]

private theorem indep_pair_le_b (A J : Finset V) (ha : G.IsIndepSet (A : Set V))
    (hj : G.IsIndepSet (J : Set V)) (hd : Disjoint A J) :
    ((A.card + J.card : ℕ) : ℝ) ≤ G.b := by
  classical
  have hB : (G.induce ((A ∪ J : Finset V) : Set V)).IsBipartite := by
    rw [SimpleGraph.induce_isBipartite_iff_exists_coloring]
    refine ⟨fun x => if x ∈ A then 0 else 1,?_⟩
    intro u hu v hv ha'
    by_cases huA : u ∈ A <;> by_cases hvA : v ∈ A
    · exact (ha huA hvA (G.ne_of_adj ha') ha').elim
    · simp [huA,hvA]
    · simp [huA,hvA]
    · have huJ := (Finset.mem_union.mp hu).resolve_left huA
      have hvJ := (Finset.mem_union.mp hv).resolve_left hvA
      exact (hj huJ hvJ (G.ne_of_adj ha') ha').elim
  unfold SimpleGraph.b
  exact_mod_cast (show A.card + J.card ≤ G.largestInducedBipartiteSubgraphSize from by
    rw [← Finset.card_union_of_disjoint hd]
    apply le_csSup
    · exact ⟨Fintype.card V, by rintro _ ⟨S,_,rfl⟩; exact S.card_le_univ⟩
    · exact ⟨A ∪ J,hB,rfl⟩)

private theorem indep_compl_le_b (A : Finset V) (ha : G.IsIndepSet (A : Set V)) :
    ((A.card + (G.induce ((A : Set V)ᶜ)).indepNum : ℕ) : ℝ) ≤ G.b := by
  classical
  let H := G.induce ((A : Set V)ᶜ)
  obtain ⟨S,hs⟩ := H.exists_isNIndepSet_indepNum
  let J := S.map (Function.Embedding.subtype (fun v => v ∈ (A : Set V)ᶜ))
  have hcard : J.card = H.indepNum := by simpa [J] using hs.card_eq
  have hd : Disjoint A J := by
    rw [Finset.disjoint_left]
    intro x hx hy
    obtain ⟨y,_,rfl⟩ := Finset.mem_map.mp hy
    exact y.property hx
  have hJ : G.IsIndepSet (J : Set V) := by
    intro u hu v hv hne huv
    obtain ⟨u,huS,rfl⟩ := Finset.mem_map.mp hu
    obtain ⟨v,hvS,rfl⟩ := Finset.mem_map.mp hv
    exact hs.isIndepSet huS hvS (fun hh => hne (congrArg Subtype.val hh)) huv
  exact hcard ▸ indep_pair_le_b G A J ha hJ hd

/-- The exact original Formal Conjectures statement, proved from the strengthening. -/
theorem exact_conjecture177 (hG : G.Connected) :
    2 * (G.indepNum : ℝ) + G.secondSmallestDegree ≤ G.Ls + G.b := by
  classical
  obtain ⟨A,hA⟩ := G.exists_isNIndepSet_indepNum
  obtain ⟨hspos,hsmax,z,hz⟩ := sigma_data G hG
  have hAcard := hA.card_eq
  by_cases hA2 : 2 ≤ A.card
  · have hex : ∃ z' ∈ A, ∀ x ∈ A, x ≠ z' → G.secondSmallestDegree ≤ G.degree x := by
      by_cases hza : z ∈ A
      · exact ⟨z,hza,fun x _ hx => hz x hx⟩
      · obtain ⟨a,ha⟩ := Finset.card_pos.mp (show 0 < A.card by omega)
        exact ⟨a,ha,fun x hx _ => hz x (fun he => hza (he ▸ hx))⟩
    obtain ⟨z',hz',hd⟩ := hex
    obtain ⟨T,hTG,hT,ht⟩ :=
      strengthened177 G A hA.isIndepSet hA2 hG z' hz' G.secondSmallestDegree hspos hd
    have hL := leaves_le_Ls G hTG hT
    have hB := indep_compl_le_b G A hA.isIndepSet
    have ht' : (A.card : ℝ) + G.secondSmallestDegree ≤
        (leafCount T : ℝ) + (G.induce ((A : Set V)ᶜ)).indepNum := by exact_mod_cast ht
    push_cast at hB
    rw [← hAcard]
    linarith
  · have hcomplete (u v : V) (hne : u ≠ v) : G.Adj u v := by
      by_contra hh
      have hUV : G.IsIndepSet (↑({u,v} : Finset V) : Set V) := by
        intro a ha b hb hne' hab
        rcases Finset.mem_insert.mp ha with hu | hu <;> rcases Finset.mem_insert.mp hb with hv | hv
        · exact hne' (hu.trans hv.symm)
        · rw [hu, Finset.mem_singleton.mp hv] at hab
          exact hh hab
        · rw [Finset.mem_singleton.mp hu,hv] at hab
          exact hh hab.symm
        · exact hne' ((Finset.mem_singleton.mp hu).trans (Finset.mem_singleton.mp hv).symm)
      have hh' := hUV.card_le_indepNum (t := {u,v})
      simp only [Finset.card_insert_of_notMem (show u ∉ ({v} : Finset V) by simpa),
        Finset.card_singleton] at hh'
      omega
    obtain ⟨u,v,huv⟩ := exists_pair_ne V
    have hS : (G.induce ({u} : Set V)).Connected := by
      letI : Nonempty ({u} : Set V) := ⟨⟨u,by simp⟩⟩
      exact ⟨SimpleGraph.Preconnected.of_subsingleton⟩
    obtain ⟨T,hTG,hT,ht⟩ := spanningTree_of_connected_dominating G {u} hS
      (fun x hx => ⟨u,by simp,hcomplete x u (by simpa using hx)⟩)
    have hleaves : Fintype.card V - 1 ≤ leafCount T := by
      have he : (Finset.univ.erase u : Finset V) ⊆ Finset.univ.filter (fun x => T.degree x = 1) := by
        intro x hx
        exact Finset.mem_filter.mpr ⟨Finset.mem_univ _,ht x (by simpa using (Finset.mem_erase.mp hx).1)⟩
      have hh := Finset.card_le_card he
      rw [Finset.card_erase_of_mem (Finset.mem_univ u),Finset.card_univ] at hh
      exact hh
    have hleaf : (G.secondSmallestDegree : ℝ) ≤ leafCount T := by
      exact_mod_cast (show G.secondSmallestDegree ≤ leafCount T by omega)
    have hs₁ (x : V) : G.IsIndepSet ({x} : Set V) := by
      intro a ha b hb hne _
      exact hne ((Set.mem_singleton_iff.mp ha).trans (Set.mem_singleton_iff.mp hb).symm)
    have hB := indep_pair_le_b G {u} {v} (by simpa using hs₁ u) (by simpa using hs₁ v)
      (by simpa using huv)
    simp only [Finset.card_singleton, Nat.reduceAdd, Nat.cast_ofNat] at hB
    have hL := leaves_le_Ls G hTG hT
    have hα : (G.indepNum : ℝ) ≤ 1 := by exact_mod_cast (show G.indepNum ≤ 1 by omega)
    linarith

end WOW177

namespace WrittenOnTheWallII.GraphConjecture177

open SimpleGraph

variable {α : Type*} [Fintype α] [DecidableEq α] [Nontrivial α]

/--
WOWII [Conjecture 177](https://www.uhd.edu/academics/sciences/mathematics-statistics/wowii/index.html):

For a simple connected graph $G$ on at least two vertices,
$$L_s(G) + b(G) \ge 2\alpha(G) + \sigma(G),$$
where $L_s(G)$ is the maximum number of leaves of a spanning tree, $b(G)$ is the order of a
largest induced bipartite subgraph, $\alpha(G)$ is the independence number and $\sigma(G)$ is
the second smallest degree.

The source notes that Waller proved $L_s(G) + b(G) \ge 2\alpha(G) + 1$.
-/
@[category research open, AMS 5]
theorem conjecture177 (G : SimpleGraph α) [DecidableRel G.Adj] (h : G.Connected) :
    2 * (G.indepNum : ℝ) + secondSmallestDegree G ≤ Ls G + b G := by
  exact WOW177.exact_conjecture177 G h

end WrittenOnTheWallII.GraphConjecture177
