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
# Rosa's conjecture on triangular cacti

*References:*
- [Wikipedia: Graceful labeling](https://en.wikipedia.org/wiki/Graceful_labeling)
- [Wikipedia: Cactus graph](https://en.wikipedia.org/wiki/Cactus_graph#Triangular_cactus)
- A. Rosa, *Cyclic Steiner Triple Systems and Labelings of Triangular Cacti*, Scientia 1 (1988),
  87–95.

A *triangular cactus* is a connected graph in which every cycle has length $3$ and every edge
lies on a cycle; equivalently, a connected graph whose blocks are all triangles.

A graph $G$ with $m$ edges is *graceful* if its vertices can be injectively labelled with
numbers from $\{0, \dots, m\}$ so that the edge labels $|f(u) - f(v)|$ are exactly
$\{1, \dots, m\}$. It is *near-graceful* if the vertices can be injectively labelled with
numbers from $\{0, \dots, m + 1\}$ so that the edge labels are exactly
$\{1, \dots, m - 1, m + 1\}$.

Rosa conjectured in 1988 that every triangular cactus is graceful or near-graceful.
-/

@[expose] public section

namespace RosaTriangularCacti

open SimpleGraph

/-- The label $|f(u) - f(v)|$ of an edge, as a function on unordered pairs. -/
def edgeLabel {V : Type*} (f : V → ℕ) : Sym2 V → ℕ :=
  Sym2.lift ⟨fun u v => ((f u : ℤ) - (f v : ℤ)).natAbs, fun u v => by
    show ((f u : ℤ) - f v).natAbs = ((f v : ℤ) - f u).natAbs
    rw [← Int.natAbs_neg, neg_sub]⟩

/-- `G` is graceful if its vertices can be injectively labelled by `0, …, m`, where `m` is
the number of edges, so that the edge labels are exactly `1, …, m`. -/
def IsGraceful {V : Type*} [Fintype V] (G : SimpleGraph V) [DecidableRel G.Adj] : Prop :=
  ∃ f : V → ℕ, Function.Injective f ∧ (∀ v, f v ≤ G.edgeFinset.card) ∧
    G.edgeFinset.image (edgeLabel f) = Finset.Icc 1 G.edgeFinset.card

/-- `G` is near-graceful if its vertices can be injectively labelled by `0, …, m + 1`, where
`m` is the number of edges, so that the edge labels are exactly `1, …, m - 1, m + 1`. -/
def IsNearGraceful {V : Type*} [Fintype V] (G : SimpleGraph V) [DecidableRel G.Adj] : Prop :=
  ∃ f : V → ℕ, Function.Injective f ∧ (∀ v, f v ≤ G.edgeFinset.card + 1) ∧
    G.edgeFinset.image (edgeLabel f) =
      (Finset.Icc 1 G.edgeFinset.card).erase G.edgeFinset.card ∪ {G.edgeFinset.card + 1}

/-- A *triangular cactus*: a connected graph in which every cycle has length `3` and every
edge lies on a triangle. -/
def IsTriangularCactus {V : Type*} (G : SimpleGraph V) : Prop :=
  G.Connected ∧
  (∀ ⦃v : V⦄ (c : G.Walk v v), c.IsCycle → c.length = 3) ∧
  (∀ ⦃u v : V⦄, G.Adj u v → ∃ w, G.Adj u w ∧ G.Adj v w)

/--
**Rosa's conjecture (1988).** Every triangular cactus is graceful or near-graceful.
-/
@[category research open, AMS 5]
theorem rosa_triangular_cacti {V : Type*} [Fintype V] (G : SimpleGraph V) [DecidableRel G.Adj]
    (hG : IsTriangularCactus G) : IsGraceful G ∨ IsNearGraceful G := by
  sorry

/-- A single vertex is a triangular cactus: it is connected and has no edges or cycles. -/
@[category test, AMS 5]
theorem isTriangularCactus_single : IsTriangularCactus (⊥ : SimpleGraph (Fin 1)) := by
  refine ⟨⟨fun u v => ?_⟩, fun v c hc => ?_, fun u v h => ?_⟩
  · exact (Subsingleton.elim u v) ▸ SimpleGraph.Reachable.refl u
  · exfalso
    have h3 := hc.three_le_length
    have h0 : c.length = 0 := by
      cases c with
      | nil => rfl
      | cons h p => exact absurd h (by simp)
    omega
  · simp at h

/-- A cycle visits at most $|V|$ vertices. -/
@[category test, AMS 5]
private lemma cycle_length_le_card {V : Type*} [Fintype V] {G : SimpleGraph V} {v : V}
    {c : G.Walk v v} (hc : c.IsCycle) : c.length ≤ Fintype.card V := by
  have hlen := hc.support_nodup.length_le_card
  have hs : c.support.tail.length = c.length := by simp [Walk.length_support]
  omega

/-- The bowtie graph: two triangles 0-1-2 and 2-3-4 sharing the vertex 2. -/
def bowtie : SimpleGraph (Fin 5) :=
  SimpleGraph.fromEdgeSet {s(0,1), s(1,2), s(0,2), s(2,3), s(3,4), s(2,4)}
instance : DecidableRel bowtie.Adj := by unfold bowtie; infer_instance

/-- Side of a vertex of the bowtie: 0 for the left triangle, 1 for the right triangle, and 2 for the middle vertex 2. -/
def side (x : Fin 5) : ℕ := if x.val < 2 then 0 else if 2 < x.val then 1 else 2

/-- No edge of the bowtie joins the left triangle directly to the right triangle. -/
@[category test, AMS 5]
private lemma side_adj {u v : Fin 5} (h : bowtie.Adj u v) : side u = 2 ∨ side v = 2 ∨ side u = side v := by
  revert u v; decide

/-- A walk from the left triangle to the right triangle passes through the middle vertex. -/
@[category test, AMS 5]
private lemma middle_of_walk : ∀ {u v : Fin 5} (p : bowtie.Walk u v), side u = 0 → side v = 1 →
    ∃ x ∈ p.support, side x = 2 := by
  intro u v p
  induction p with
  | nil => intro h0 h1; omega
  | cons h p ih =>
    intro h0 h1
    rename_i a b w
    by_cases hb : side b = 2
    · exact ⟨b, by simp, hb⟩
    · have hs := side_adj h
      have : side b = 0 := by omega
      obtain ⟨x, hx, hsx⟩ := ih this h1
      exact ⟨x, by simp [hx], hsx⟩

/-- A walk from the right triangle to the left triangle passes through the middle vertex. -/
@[category test, AMS 5]
private lemma middle_of_walk' {u v : Fin 5} (p : bowtie.Walk u v) (h0 : side u = 1) (h1 : side v = 0) :
    ∃ x ∈ p.support, side x = 2 := by
  obtain ⟨x, hx, hsx⟩ := middle_of_walk p.reverse h1 h0
  exact ⟨x, by rwa [Walk.support_reverse, List.mem_reverse] at hx, hsx⟩

/-- A vertex of a walk other than its start lies on the tail of its support. -/
@[category test, AMS 5]
private lemma tail_of_mem_support {u w : Fin 5} (p : bowtie.Walk u w) {a : Fin 5} (ha : a ∈ p.support)
    (hne : a ≠ u) : a ∈ p.support.tail := by
  cases p with
  | nil =>
    simp only [Walk.support_nil, List.mem_singleton] at ha
    exact absurd ha hne
  | cons h p =>
    simp only [Walk.support_cons, List.tail_cons]
    simp only [Walk.support_cons, List.mem_cons] at ha
    rcases ha with h' | h'
    · exact absurd h' hne
    · exact h'

/-- For a non-nil closed walk, the tail of the support contains exactly the vertices of the support. -/
@[category test, AMS 5]
private lemma mem_support_iff_mem_tail {v : Fin 5} (c : bowtie.Walk v v) (hnil : ¬ c.Nil) (x : Fin 5) :
    x ∈ c.support.tail ↔ x ∈ c.support := by
  refine ⟨List.mem_of_mem_tail, fun hx => ?_⟩
  by_cases hxv : x = v
  · subst hxv
    exact Walk.end_mem_tail_support hnil
  · exact tail_of_mem_support c hx hxv

/-- Every cycle of the bowtie has length 3. -/
@[category test, AMS 5]
private lemma bowtie_cycle_length {v : Fin 5} (c : bowtie.Walk v v) (hc : c.IsCycle) : c.length = 3 := by
  have h3 := hc.three_le_length
  have hcard := cycle_length_le_card hc
  simp at hcard
  by_contra hne
  set L := c.support.tail with hL
  have hnd : L.Nodup := hc.support_nodup
  have hLlen : L.length = c.length := by simp [hL, Walk.length_support]
  have hmemL : ∀ x, x ∈ L ↔ x ∈ c.support := fun x => mem_support_iff_mem_tail c hc.not_nil x
  by_cases hboth : (∃ x ∈ c.support, side x = 0) ∧ (∃ y ∈ c.support, side y = 1)
  · obtain ⟨⟨x, hx, hsx⟩, ⟨y, hy, hsy⟩⟩ := hboth
    let r := c.rotate x hx
    have hr : r.IsCycle := hc.rotate hx
    have hy' : y ∈ r.support := (Walk.mem_support_rotate_iff c x hx).2 hy
    let p := r.takeUntil y hy'
    let q := r.dropUntil y hy'
    obtain ⟨a, ha, hsa⟩ := middle_of_walk p hsx hsy
    obtain ⟨b, hb, hsb⟩ := middle_of_walk' q hsy hsx
    have ha2 : a = 2 := by
      have : a.val = 2 := by unfold side at hsa; split_ifs at hsa <;> omega
      exact Fin.ext this
    have hb2 : b = 2 := by
      have : b.val = 2 := by unfold side at hsb; split_ifs at hsb <;> omega
      exact Fin.ext this
    subst ha2; subst hb2
    have hx2 : x ≠ 2 := by intro h; rw [h] at hsx; simp [side] at hsx
    have hy2 : y ≠ 2 := by intro h; rw [h] at hsy; simp [side] at hsy
    have hspec := Walk.take_spec r hy'
    have hsup : p.support ++ q.support.tail = r.support := by
      rw [← Walk.support_append, hspec]
    have hrot : r.support.tail.Nodup := hr.support_nodup
    have ha_tail : (2 : Fin 5) ∈ p.support.tail := tail_of_mem_support p ha (Ne.symm hx2)
    have hb_tail : (2 : Fin 5) ∈ q.support.tail := tail_of_mem_support q hb (Ne.symm hy2)
    have hrt : r.support.tail = p.support.tail ++ q.support.tail := by
      rw [← hsup]
      cases hp : p.support with
      | nil => simp [hp] at ha
      | cons z zs => simp
    rw [hrt, List.nodup_append] at hrot
    exact hrot.2.2 2 ha_tail 2 hb_tail rfl
  · have hsub : (∀ z ∈ L, z ∈ ({0, 1, 2} : Finset (Fin 5))) ∨
        (∀ z ∈ L, z ∈ ({2, 3, 4} : Finset (Fin 5))) := by
      by_cases hl : ∃ x ∈ c.support, side x = 0
      · left
        intro z hz
        have hz' : z ∈ c.support := (hmemL z).1 hz
        have : side z ≠ 1 := fun h => hboth ⟨hl, ⟨z, hz', h⟩⟩
        clear hz hz' hl hboth
        revert this
        revert z
        decide
      · right
        intro z hz
        have hz' : z ∈ c.support := (hmemL z).1 hz
        have : side z ≠ 0 := fun h => hl ⟨z, hz', h⟩
        clear hz hz' hl hboth
        revert this
        revert z
        decide
    have hlen3 : L.length ≤ 3 := by
      have key : ∀ T : Finset (Fin 5), T.card = 3 → (∀ z ∈ L, z ∈ T) → L.length ≤ 3 := by
        intro T hT hsub
        have h1 : L.toFinset ⊆ T := fun z hz => hsub z (List.mem_toFinset.1 hz)
        have h2 := Finset.card_le_card h1
        rw [List.toFinset_card_of_nodup hnd, hT] at h2
        exact h2
      rcases hsub with h | h
      · exact key _ (by decide) h
      · exact key _ (by decide) h
    omega


/-- The triangle $K_3$ is a triangular cactus. -/
@[category test, AMS 5]
theorem isTriangularCactus_triangle : IsTriangularCactus (⊤ : SimpleGraph (Fin 3)) := by
  refine ⟨by decide, ?_, by decide⟩
  intro v c hc
  have h1 := hc.three_le_length
  have h2 := cycle_length_le_card hc
  simp at h2
  omega

/-- The triangle $K_3$ is graceful, via the labels $0, 1, 3$. -/
@[category test, AMS 5]
theorem isGraceful_triangle : IsGraceful (⊤ : SimpleGraph (Fin 3)) :=
  ⟨![0, 1, 3], by decide, by decide, by decide⟩

/-- The bowtie is a triangular cactus. -/
@[category test, AMS 5]
theorem isTriangularCactus_bowtie : IsTriangularCactus bowtie :=
  ⟨by decide, fun _ _ hc => bowtie_cycle_length _ hc, by decide⟩

/-- The bowtie is near-graceful, via the labels $0, 2, 7, 3, 4$. (It is not graceful.) -/
@[category test, AMS 5]
theorem isNearGraceful_bowtie : IsNearGraceful bowtie :=
  ⟨![0, 2, 7, 3, 4], by decide, by decide, by decide⟩

/-- The $4$-cycle is not a triangular cactus, since none of its edges lies on a triangle. -/
@[category test, AMS 5]
theorem not_isTriangularCactus_cycleGraph_four : ¬ IsTriangularCactus (cycleGraph 4) := by
  rintro ⟨-, -, hedge⟩
  obtain ⟨w, hw1, hw2⟩ := hedge (u := 0) (v := 1) (by decide)
  revert hw1 hw2
  revert w
  decide


end RosaTriangularCacti
