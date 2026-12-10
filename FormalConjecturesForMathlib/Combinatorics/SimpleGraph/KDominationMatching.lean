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

public import FormalConjecturesForMathlib.Combinatorics.SimpleGraph.Domination
public import FormalConjecturesForMathlib.Combinatorics.SimpleGraph.Matching
public import Mathlib.Algebra.BigOperators.Ring.Finset
public import Mathlib.Algebra.Order.BigOperators.Group.Finset
public import Mathlib.Combinatorics.SimpleGraph.Connectivity.Finite
public import Mathlib.Combinatorics.SimpleGraph.Tutte

@[expose] public section

/-!
# 2-domination and matchings

If every vertex of a finite graph $G$ has degree at least $3$, then $\gamma_2(G) \le \mu(G)$.
This is the case $k = 2$ of Rautenbach and Volkmann, *New bounds on the $k$-domination number and
the $k$-tuple domination number*, Appl. Math. Lett. 20 (2007) 98–102.

Main results

* `SimpleGraph.exists_matching_and_set`: the hard direction of the Tutte–Berge formula, derived from
  Mathlib's `SimpleGraph.tutte`. Join $G$ with $k$ universal vertices; the join has no Tutte
  violator, and its perfect matching restricts to a matching of $G$ that misses at most $k$
  vertices.
* `SimpleGraph.exists_large_locally_optimal_set`: a vertex set that has at most half of the
  neighbours of each of its vertices on its own side, taking the larger side in every component.
  This is the locally optimal cut of Caro and Roditty, *A note on the $k$-domination number of a
  graph*, Int. J. Math. Math. Sci. 13 (1990) 205–206.
* `SimpleGraph.kDominationNumber_two_le_matchingNumber`: $\gamma_2(G) \le \mu(G)$ when every degree
  is at least $3$.

The proof of the last result follows an argument that Kino1994 posted on formal-conjectures
[pull request 9281](https://github.com/google-deepmind/formal-conjectures/pull/9281).
-/

namespace SimpleGraph

variable {V : Type*} [Fintype V] [DecidableEq V]

/-- The number of odd components of `G - u`. -/
noncomputable def oddAfterDelete (G : SimpleGraph V) (u : Set V) : ℕ :=
  ((⊤ : G.Subgraph).deleteVerts u).coe.oddComponents.ncard

/-- `G` joined with `k` new vertices, each adjacent to every other vertex. -/
def joinUniv (G : SimpleGraph V) (k : ℕ) : SimpleGraph (V ⊕ Fin k) where
  Adj
    | .inl a, .inl b => G.Adj a b
    | .inl _, .inr _ => True
    | .inr _, .inl _ => True
    | .inr i, .inr j => i ≠ j
  symm := ⟨by rintro (a | i) (b | j) h <;> simp_all [G.adj_comm, eq_comm]⟩
  loopless := ⟨by rintro (a | i) h <;> simp_all⟩

omit [DecidableEq V] in
/-- Parity: `odd(G - u)` has the parity of `n - |u|`. -/
lemma oddAfterDelete_add_ncard_even (G : SimpleGraph V) (u : Set V) :
    Even (G.oddAfterDelete u + u.ncard + Fintype.card V) := by
  have h1 := odd_ncard_oddComponents (G := ((⊤ : G.Subgraph).deleteVerts u).coe)
  have h2 : Nat.card ((⊤ : G.Subgraph).deleteVerts u).verts + u.ncard = Fintype.card V := by
    rw [Subgraph.deleteVerts_verts, Subgraph.verts_top, Nat.card_coe_set_eq,
      Set.ncard_sdiff_add_ncard_of_subset (Set.subset_univ u), Set.ncard_univ,
      Nat.card_eq_fintype_card]
  unfold oddAfterDelete
  set a := ((⊤ : G.Subgraph).deleteVerts u).coe.oddComponents.ncard
  set m := Nat.card ((⊤ : G.Subgraph).deleteVerts u).verts
  have hev : Even (a + m) :=
    Nat.even_add.mpr (by rw [← Nat.not_odd_iff_even, ← Nat.not_odd_iff_even, h1])
  rw [← h2, show a + u.ncard + (m + u.ncard) = (a + m) + 2 * u.ncard by ring]
  exact hev.add (even_two_mul _)

/-- If a new vertex survives the deletion, `G' - S` is connected, so it has at most one odd
component. -/
lemma joinUniv_oddAfterDelete_le_one (G : SimpleGraph V) (k : ℕ) (S : Set (V ⊕ Fin k))
    (hS : ∃ i, Sum.inr i ∉ S) : (G.joinUniv k).oddAfterDelete S ≤ 1 := by
  obtain ⟨i, hi⟩ := hS
  set H := (⊤ : (G.joinUniv k).Subgraph).deleteVerts S
  have hw : (Sum.inr i : V ⊕ Fin k) ∈ H.verts := by simp [H, hi]
  have hconn : H.coe.Preconnected := by
    have hreach : ∀ x : H.verts, H.coe.Reachable x ⟨_, hw⟩ := by
      rintro ⟨x, hx⟩
      by_cases hxw : x = Sum.inr i
      · subst hxw; rfl
      · refine Adj.reachable ?_
        have hxS : x ∉ S := by simpa [H] using hx
        show H.Adj x (Sum.inr i)
        rw [Subgraph.deleteVerts_adj]
        refine ⟨trivial, hxS, trivial, hi, ?_⟩
        rw [Subgraph.top_adj]
        rcases x with a | j
        · trivial
        · exact fun h => hxw (by rw [h])
    exact fun x y => (hreach x).trans (hreach y).symm
  have := hconn.subsingleton_connectedComponent
  unfold oddAfterDelete
  exact Set.ncard_le_one_iff_subsingleton.mpr (Set.subsingleton_of_subsingleton)

/-- Isomorphic finite graphs have the same number of odd components. -/
lemma ncard_oddComponents_of_iso {W W' : Type*} [Finite W] {H : SimpleGraph W}
    {H' : SimpleGraph W'} (φ : H ≃g H') :
    H.oddComponents.ncard = H'.oddComponents.ncard := by
  have hsupp : ∀ C : H.ConnectedComponent,
      (φ.connectedComponentEquiv C).supp.ncard = C.supp.ncard := by
    intro C
    rw [← Nat.card_coe_set_eq, ← Nat.card_coe_set_eq]
    exact (Nat.card_congr (ConnectedComponent.isoEquivSupp φ C)).symm
  have himage : H'.oddComponents = φ.connectedComponentEquiv '' H.oddComponents := by
    ext C'
    obtain ⟨C, rfl⟩ := φ.connectedComponentEquiv.surjective C'
    simp only [oddComponents, Set.mem_ofPred_eq, hsupp,
      Set.mem_image, EmbeddingLike.apply_eq_iff_eq, exists_eq_right]
  rw [himage, Set.ncard_image_of_injective _ φ.connectedComponentEquiv.injective]

omit [DecidableEq V] in
/-- If every new vertex is deleted, `G' - S` is `G - u` for the old vertices `u` of `S`. -/
lemma joinUniv_oddAfterDelete_eq (G : SimpleGraph V) (k : ℕ) (S : Set (V ⊕ Fin k))
    (hS : ∀ i, Sum.inr i ∈ S) :
    (G.joinUniv k).oddAfterDelete S = G.oddAfterDelete (Sum.inl ⁻¹' S) := by
  set u := Sum.inl ⁻¹' S
  set H := (⊤ : G.Subgraph).deleteVerts u
  set H' := (⊤ : (G.joinUniv k).Subgraph).deleteVerts S
  have hmem : ∀ a : H.verts, (Sum.inl a.1 : V ⊕ Fin k) ∈ H'.verts := by
    rintro ⟨a, ha⟩
    simpa [H, H', u] using ha
  let f : H.verts → H'.verts := fun a => ⟨Sum.inl a.1, hmem a⟩
  have hf : Function.Bijective f := by
    refine ⟨fun a b hab => Subtype.ext (Sum.inl_injective (congrArg Subtype.val hab)), ?_⟩
    rintro ⟨x, hx⟩
    rcases x with a | i
    · refine ⟨⟨a, by simpa [H, H', u] using hx⟩, rfl⟩
    · exact absurd (hS i) (by simpa [H'] using hx)
  let φ : H.coe ≃g H'.coe :=
    { toEquiv := Equiv.ofBijective f hf
      map_rel_iff' := by
        rintro ⟨a, ha⟩ ⟨b, hb⟩
        simp only [Equiv.ofBijective_apply, f, Subgraph.coe_adj, H, H',
          Subgraph.deleteVerts_adj, Subgraph.top_adj]
        simp only [joinUniv, u, Set.mem_preimage]
        exact ⟨fun h => ⟨trivial, h.2.1, trivial, h.2.2.2.1, h.2.2.2.2⟩,
          fun h => ⟨trivial, h.2.1, trivial, h.2.2.2.1, h.2.2.2.2⟩⟩ }
  exact (ncard_oddComponents_of_iso φ).symm

/-- If no set beats `k`, and `k` has the parity of `n`, the join has no Tutte violator. -/
lemma joinUniv_not_isTutteViolator (G : SimpleGraph V) (k : ℕ)
    (hk : ∀ u : Set V, (G.oddAfterDelete u : ℤ) - u.ncard ≤ k)
    (hpar : Even (k + Fintype.card V)) (S : Set (V ⊕ Fin k)) :
    ¬ (G.joinUniv k).IsTutteViolator S := by
  change ¬ S.ncard < (G.joinUniv k).oddAfterDelete S
  rw [not_lt]
  by_cases h : ∀ i, Sum.inr i ∈ S
  · rw [G.joinUniv_oddAfterDelete_eq k S h]
    set u := Sum.inl ⁻¹' S
    have hS : S = Sum.inl '' u ∪ Sum.inr '' Set.univ := by
      ext x
      rcases x with a | i
      · simp [u]
      · simp [h i]
    have hcard : S.ncard = u.ncard + k := by
      rw [hS, Set.ncard_union_eq (by
          rw [Set.disjoint_left]; rintro _ ⟨a, -, rfl⟩ ⟨i, -, hi⟩; cases hi),
        Set.ncard_image_of_injective _ Sum.inl_injective,
        Set.ncard_image_of_injective _ Sum.inr_injective, Set.ncard_univ, Nat.card_eq_fintype_card,
        Fintype.card_fin]
    have := hk u
    omega
  · push Not at h
    have hle := G.joinUniv_oddAfterDelete_le_one k S h
    rcases S.eq_empty_or_nonempty with rfl | hne
    · have hev := (G.joinUniv k).oddAfterDelete_add_ncard_even ∅
      rw [Set.ncard_empty, Fintype.card_sum, Fintype.card_fin, add_zero] at hev
      have : Even ((G.joinUniv k).oddAfterDelete ∅) := by
        rw [show Fintype.card V + k = k + Fintype.card V by ring] at hev
        exact (Nat.even_add.mp hev).mpr hpar
      rw [Set.ncard_empty]
      rcases Nat.even_iff.mp this with h0
      omega
    · have := (Set.ncard_pos).mpr hne
      omega

omit [DecidableEq V] in
/-- A perfect matching of the join gives a matching of `G` that misses at most `k` vertices. -/
lemma exists_matching_of_joinUniv (G : SimpleGraph V) (k : ℕ)
    (M : (G.joinUniv k).Subgraph) (hM : M.IsPerfectMatching) :
    ∃ N : G.Subgraph, N.IsMatching ∧ Fintype.card V ≤ N.verts.ncard + k := by
  classical
  -- the edges of `M` between old vertices
  let N : G.Subgraph :=
    { verts := {a | ∃ b, M.Adj (.inl a) (.inl b)}
      Adj := fun a b => M.Adj (.inl a) (.inl b)
      adj_sub := fun h => M.adj_sub h
      edge_vert := fun h => ⟨_, h⟩
      symm := ⟨fun _ _ h => M.symm.symm _ _ h⟩ }
  have hN : N.IsMatching := by
    rintro a ⟨b, hb⟩
    refine ⟨b, hb, fun b' hb' => ?_⟩
    obtain ⟨w, -, hw⟩ := hM.1 (M.edge_vert hb)
    exact Sum.inl_injective ((hw _ hb').trans (hw _ hb).symm)
  refine ⟨N, hN, ?_⟩
  -- each old vertex outside `N` is matched to a new vertex, and different ones to different ones
  have hpart : ∀ a : V, ∃ w, M.Adj (.inl a) w := fun a => (hM.1 (hM.2 (.inl a))).exists
  choose p hp using hpart
  have hmaps : ∀ a ∈ N.vertsᶜ, p a ∈ Set.range (Sum.inr : Fin k → V ⊕ Fin k) := by
    intro a ha
    rcases hpa : p a with b | i
    · exact absurd ⟨b, hpa ▸ hp a⟩ ha
    · exact ⟨i, rfl⟩
  have hinj : Set.InjOn p N.vertsᶜ := by
    intro a _ a' _ h
    have h1 := hp a
    have h2 := hp a'
    rw [h] at h1
    obtain ⟨w, -, hw⟩ := hM.1 (M.edge_vert h2.symm)
    exact Sum.inl_injective ((hw _ h1.symm).trans (hw _ h2.symm).symm)
  have hle := Set.ncard_le_ncard_of_injOn p hmaps hinj
  rw [← Set.image_univ, Set.ncard_image_of_injective _ Sum.inr_injective, Set.ncard_univ,
    Nat.card_eq_fintype_card, Fintype.card_fin] at hle
  have hsum := Set.ncard_add_ncard_compl N.verts
  rw [Nat.card_eq_fintype_card] at hsum
  omega

/-- **Tutte–Berge**, hard direction. -/
theorem exists_matching_and_set (G : SimpleGraph V) :
    ∃ (N : G.Subgraph) (u : Set V), N.IsMatching ∧
      (Fintype.card V : ℤ) - N.verts.ncard ≤ (G.oddAfterDelete u : ℤ) - u.ncard := by
  classical
  -- the largest value of `odd(G - u) - |u|`, attained at `u₀`
  obtain ⟨u₀, -, hu₀⟩ := Finset.exists_max_image (Finset.univ : Finset (Set V))
    (fun u => (G.oddAfterDelete u : ℤ) - u.ncard) ⟨∅, Finset.mem_univ _⟩
  set K : ℤ := (G.oddAfterDelete u₀ : ℤ) - u₀.ncard
  have hK0 : 0 ≤ K := by
    have := hu₀ ∅ (Finset.mem_univ _)
    simp only [Set.ncard_empty, Nat.cast_zero, sub_zero] at this
    exact le_trans (Nat.cast_nonneg _) this
  obtain ⟨k, hk⟩ : ∃ k : ℕ, (k : ℤ) = K := ⟨K.toNat, Int.toNat_of_nonneg hK0⟩
  have hpar : Even (k + Fintype.card V) := by
    have h := G.oddAfterDelete_add_ncard_even u₀
    have : (k : ℤ) + Fintype.card V =
        ((G.oddAfterDelete u₀ + u₀.ncard + Fintype.card V : ℕ) : ℤ) - 2 * u₀.ncard := by
      push_cast; omega
    have h' : Even ((k : ℤ) + Fintype.card V) := by
      rw [this]; exact (Int.even_coe_nat _ |>.mpr h).sub (even_two_mul _)
    exact_mod_cast h'
  have hnv : ∀ S, ¬ (G.joinUniv k).IsTutteViolator S :=
    G.joinUniv_not_isTutteViolator k (fun u => hk ▸ hu₀ u (Finset.mem_univ _)) hpar
  obtain ⟨M, hM⟩ := (tutte (G := G.joinUniv k)).mpr hnv
  obtain ⟨N, hN, hcard⟩ := G.exists_matching_of_joinUniv k M hM
  exact ⟨N, u₀, hN, by omega⟩

end SimpleGraph

/-!
## A locally optimal cut

Every finite graph has a vertex set `P` such that each vertex has at most half of its neighbours
on its own side. Proof: take `P` minimising the number of ordered adjacent pairs on the same side.
Moving a vertex with more than half of its neighbours on its own side lowers that number.
-/

namespace SimpleGraph

open Finset

variable {W : Type*} [Fintype W] [DecidableEq W] (H : SimpleGraph W) [DecidableRel H.Adj]

/-- `1` if `x` and `y` are adjacent and on the same side of `P`. -/
def sameSide (P : Finset W) (x y : W) : ℤ :=
  if H.Adj x y ∧ (x ∈ P ↔ y ∈ P) then 1 else 0

/-- The number of neighbours of `v` on its own side of `P`. -/
def sameCount (P : Finset W) (v : W) : ℤ := ∑ y, H.sameSide P v y

/-- The number of ordered adjacent pairs on the same side of `P`. -/
def monoPairs (P : Finset W) : ℤ := ∑ x, H.sameCount P x

omit [Fintype W] in
lemma sameSide_comm (P : Finset W) (x y : W) : H.sameSide P x y = H.sameSide P y x := by
  unfold sameSide
  by_cases h : H.Adj x y
  · by_cases hx : x ∈ P <;> by_cases hy : y ∈ P <;> simp [h, h.symm, hx, hy]
  · have h' : ¬ H.Adj y x := fun h' => h h'.symm
    simp [h, h']

omit [DecidableEq W] in
lemma sum_adj_one (v : W) : ∑ y, (if H.Adj v y then (1 : ℤ) else 0) = H.degree v := by
  rw [Finset.sum_boole, ← card_neighborFinset_eq_degree, neighborFinset_eq_filter]

/-- Moving `v` to the other side changes `monoPairs` by `2 (deg v - 2 sameCount v)`. -/
lemma monoPairs_flip (P : Finset W) (v : W) :
    H.monoPairs (symmDiff P {v}) =
      H.monoPairs P + 2 * (H.degree v - 2 * H.sameCount P v) := by
  set P' := symmDiff P {v}
  -- the change of one term
  let e : W → W → ℤ := fun x y =>
    if H.Adj x y ∧ (x = v ∨ y = v) then 1 - 2 * H.sameSide P x y else 0
  have hpt : ∀ x y, H.sameSide P' x y = H.sameSide P x y + e x y := by
    intro x y
    by_cases hadj : H.Adj x y
    · have hxy : x ≠ y := H.ne_of_adj hadj
      simp only [sameSide, e, P', Finset.mem_symmDiff, Finset.mem_singleton, hadj, true_and]
      by_cases hxP : x ∈ P <;> by_cases hyP : y ∈ P <;> by_cases hx : x = v <;>
        by_cases hy : y = v <;> simp_all
    · simp [sameSide, e, hadj]
  -- split the change into the terms with `x = v` and with `y = v`
  have he : ∀ x y, e x y = (if x = v then e v y else 0) + (if y = v then e x v else 0) := by
    intro x y
    by_cases hx : x = v <;> by_cases hy : y = v
    · simp [e, hx, hy]
    · simp [hx, hy]
    · simp [hx, hy]
    · simp [e, hx, hy]
  have hrow : ∑ y, e v y = H.degree v - 2 * H.sameCount P v := by
    rw [← sum_adj_one, sameCount, Finset.mul_sum, ← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun y _ => ?_
    by_cases h : H.Adj v y <;> simp [e, h, sameSide]
  have hcol : ∑ x, e x v = H.degree v - 2 * H.sameCount P v := by
    rw [← hrow]
    refine Finset.sum_congr rfl fun x _ => ?_
    simp only [e, H.adj_comm x v, or_comm, H.sameSide_comm P x v]
  calc H.monoPairs P'
      = ∑ x, ∑ y, (H.sameSide P x y + e x y) := by
        simp only [monoPairs, sameCount, hpt]
    _ = H.monoPairs P + ∑ x, ∑ y, e x y := by
        simp only [monoPairs, sameCount, Finset.sum_add_distrib]
    _ = H.monoPairs P + (∑ y, e v y + ∑ x, e x v) := by
        congr 1
        rw [show (∑ x, ∑ y, e x y) = ∑ x, ∑ y,
            ((if x = v then e v y else 0) + (if y = v then e x v else 0)) from
          Finset.sum_congr rfl fun x _ => Finset.sum_congr rfl fun y _ => he x y]
        simp only [Finset.sum_add_distrib, Finset.sum_ite_irrel, Finset.sum_const_zero,
          Finset.sum_ite_eq', Finset.mem_univ, ite_true]
    _ = H.monoPairs P + 2 * (H.degree v - 2 * H.sameCount P v) := by
        rw [hrow, hcol]; ring

/-- **Locally optimal cut.** -/
theorem exists_locally_optimal_cut :
    ∃ P : Finset W, ∀ v, 2 * H.sameCount P v ≤ H.degree v := by
  obtain ⟨P, -, hP⟩ := Finset.exists_min_image (Finset.univ : Finset (Finset W)) H.monoPairs
    ⟨∅, Finset.mem_univ _⟩
  refine ⟨P, fun v => ?_⟩
  by_contra hv
  have := hP (symmDiff P {v}) (Finset.mem_univ _)
  rw [H.monoPairs_flip P v] at this
  omega

/-- A locally optimal set that takes the larger side in every component. -/
theorem exists_large_locally_optimal_set :
    ∃ A : Finset W, (∀ v, 2 * H.sameCount A v ≤ H.degree v) ∧
      Fintype.card W + H.oddComponents.ncard ≤ 2 * A.card := by
  classical
  obtain ⟨P, hP⟩ := H.exists_locally_optimal_cut
  set comp := H.connectedComponentMk
  set size : H.ConnectedComponent → ℕ := fun c => #{x | comp x = c}
  set pc : H.ConnectedComponent → ℕ := fun c => #{x ∈ P | comp x = c}
  set flip : H.ConnectedComponent → Prop := fun c => 2 * pc c < size c
  set A : Finset W := {x | x ∈ P ↔ ¬ flip (comp x)}
  refine ⟨A, fun v => ?_, ?_⟩
  · -- adjacent vertices lie in one component, so `A` has the same sides as `P` there
    have hsame : H.sameCount A v = H.sameCount P v := by
      unfold sameCount
      refine Finset.sum_congr rfl fun y _ => ?_
      by_cases hadj : H.Adj v y
      · have hc : comp v = comp y := ConnectedComponent.connectedComponentMk_eq_of_adj hadj
        unfold sameSide
        simp only [A, Finset.mem_filter, Finset.mem_univ, true_and, hc]
        by_cases hv : v ∈ P <;> by_cases hy : y ∈ P <;> by_cases hf : flip (comp y) <;>
          simp [hadj, hv, hy, hf]
      · simp [sameSide, hadj]
    rw [hsame]; exact hP v
  · -- in each component, `A` has at least half of the vertices, and more if the size is odd
    have hcomp : ∀ c, size c + (if Odd (size c) then 1 else 0) ≤ 2 * #{x ∈ A | comp x = c} := by
      intro c
      have hpc : pc c ≤ size c := Finset.card_le_card (Finset.filter_subset_filter _
        (Finset.subset_univ P))
      by_cases hf : flip c
      · have hA : ({x ∈ A | comp x = c} : Finset W) =
            ({x | comp x = c} : Finset W) \ ({x ∈ P | comp x = c} : Finset W) := by
          ext x
          by_cases hx : comp x = c
          · simp [A, hx, hf]
          · simp [hx]
        have hcard : #{x ∈ A | comp x = c} = size c - pc c := by
          rw [hA, Finset.card_sdiff_of_subset (Finset.filter_subset_filter _
            (Finset.subset_univ P))]
        rw [hcard]
        have : 2 * pc c < size c := hf
        split_ifs <;> omega
      · have hA : {x ∈ A | comp x = c} = {x ∈ P | comp x = c} := by
          ext x
          by_cases hx : comp x = c
          · simp [A, hx, hf]
          · simp [hx]
        rw [hA]
        change size c + _ ≤ 2 * pc c
        have : ¬ 2 * pc c < size c := hf
        split_ifs with ho
        · have := Nat.odd_iff.mp ho
          omega
        · omega
    have hW : Fintype.card W = ∑ c, size c :=
      Finset.card_eq_sum_card_fiberwise (f := comp) (s := Finset.univ) (t := Finset.univ)
        (fun _ _ => Finset.mem_coe.mpr (Finset.mem_univ _))
    have hAc : A.card = ∑ c, #{x ∈ A | comp x = c} :=
      Finset.card_eq_sum_card_fiberwise (fun _ _ => Finset.mem_coe.mpr (Finset.mem_univ _))
    have hsupp : ∀ c : H.ConnectedComponent, c.supp.ncard = size c := by
      intro c
      rw [Set.ncard_eq_toFinset_card']
      congr 1
      ext x
      simp [ConnectedComponent.mem_supp_iff, comp]
    have hodd : H.oddComponents.ncard = ∑ c, (if Odd (size c) then 1 else 0) := by
      rw [Finset.sum_boole, Set.ncard_eq_toFinset_card']
      simp only [Nat.cast_id]
      congr 1
      ext c
      simp [oddComponents, hsupp]
    rw [hW, hodd, hAc, ← Finset.sum_add_distrib, Finset.mul_sum]
    exact Finset.sum_le_sum fun c _ => hcomp c


/-! ### 2-domination and matchings -/

variable {V : Type*} [Fintype V] [DecidableEq V] (G : SimpleGraph V) [DecidableRel G.Adj]

/-- **`γ₂ ≤ μ` for minimum degree at least 3** (Rautenbach–Volkmann, the case `k = 2`).
There are a set `D` such that every vertex outside `D` has at least two neighbours in `D`, and a
matching `N` with `2 |D| ≤ |V(N)|`. -/
theorem exists_twoDominating_le_matching (hδ : ∀ v, 3 ≤ G.degree v) :
    ∃ (D : Finset V) (N : G.Subgraph), N.IsMatching ∧
      (∀ v ∉ D, 2 ≤ #{w ∈ D | G.Adj v w}) ∧ 2 * D.card ≤ N.verts.ncard := by
  classical
  obtain ⟨N, u, hN, hTB⟩ := G.exists_matching_and_set
  set Hs := (⊤ : G.Subgraph).deleteVerts u
  set H := Hs.coe
  obtain ⟨A, hAopt, hAcard⟩ := H.exists_large_locally_optimal_set
  -- sizes
  have hW : Fintype.card Hs.verts + u.ncard = Fintype.card V := by
    rw [← Nat.card_eq_fintype_card, Subgraph.deleteVerts_verts, Subgraph.verts_top,
      Nat.card_coe_set_eq, Set.ncard_sdiff_add_ncard_of_subset (Set.subset_univ u), Set.ncard_univ,
      Nat.card_eq_fintype_card]
  have hodd : G.oddAfterDelete u = H.oddComponents.ncard := rfl
  set A' : Finset V := A.map (Function.Embedding.subtype _)
  have hA'card : A'.card = A.card := Finset.card_map _
  refine ⟨Finset.univ \ A', N, hN, fun v hv => ?_, ?_⟩
  · -- a vertex of `A` has at most half of its `H`-neighbours in `A`
    have hvA : v ∈ A' := by simpa using hv
    obtain ⟨a, haA, hav⟩ := Finset.mem_map.mp hvA
    simp only [Function.Embedding.coe_subtype] at hav
    subst hav
    have hnot : ∀ b : Hs.verts, (b : V) ∉ u := fun b => by simpa [Hs] using b.2
    -- neighbours of `a` inside `A'` correspond to `H`-neighbours inside `A`
    have hin : ({w ∈ A' | G.Adj a w} : Finset V) =
        ({b ∈ A | H.Adj a b} : Finset Hs.verts).map (Function.Embedding.subtype _) := by
      ext w
      simp only [A', Finset.mem_filter, Finset.mem_map, Function.Embedding.coe_subtype]
      constructor
      · rintro ⟨⟨b, hb, rfl⟩, hadj⟩
        refine ⟨b, ⟨hb, ?_⟩, rfl⟩
        show Hs.Adj a b
        rw [Subgraph.deleteVerts_adj]
        exact ⟨trivial, hnot a, trivial, hnot b, hadj⟩
      · rintro ⟨b, ⟨hb, hadj⟩, rfl⟩
        exact ⟨⟨b, hb, rfl⟩, Subgraph.coe_adj_sub _ _ _ hadj⟩
    have hsame : H.sameCount A a = #{b ∈ A | H.Adj a b} := by
      unfold sameCount sameSide
      rw [Finset.sum_boole]
      congr 2
      ext b
      simp [haA, and_comm]
    have hdegH : H.degree a ≤ G.degree a := by
      rw [← card_neighborFinset_eq_degree, ← card_neighborFinset_eq_degree]
      refine Finset.card_le_card_of_injOn Subtype.val (fun b hb => ?_)
        Subtype.val_injective.injOn
      rw [Finset.mem_coe, mem_neighborFinset] at hb ⊢
      exact Subgraph.coe_adj_sub _ _ _ hb
    have hsplit : #{w ∈ A' | G.Adj a w} + #{w ∈ Finset.univ \ A' | G.Adj a w} =
        G.degree a := by
      rw [← card_neighborFinset_eq_degree,
        ← Finset.card_filter_add_card_filter_not (s := G.neighborFinset a) (fun w => w ∈ A')]
      congr 2 <;> ext w <;> simp [and_comm]
    have hopt := hAopt a
    rw [hsame] at hopt
    -- the two `H.degree a` use different (equal) `Fintype` instances
    have hle : (2 : ℤ) * #{b ∈ A | H.Adj a b} ≤ G.degree a := by
      refine hopt.trans ?_
      have h' : ((H.degree a : ℕ) : ℤ) ≤ (G.degree a : ℤ) := by exact_mod_cast hdegH
      exact (Eq.le (by congr; exact Subsingleton.elim _ _)).trans h'
    have h3 := hδ a
    rw [hin, Finset.card_map] at hsplit
    clear hopt hdegH
    omega
  · -- the count: `2 |D| = 2 (n - |A|) ≤ n + |u| - odd(G - u) ≤ |V(N)|`
    have hAle : A'.card ≤ Fintype.card V := Finset.card_le_univ _
    rw [Finset.card_sdiff_of_subset (Finset.subset_univ _), Finset.card_univ]
    have h1 := hAcard
    rw [← hodd] at h1
    omega

omit [Fintype V] [DecidableEq V] [DecidableRel G.Adj] in
lemma ncard_verts_le_of_isMatching (N : G.Subgraph) (hN : N.IsMatching) [Fintype N.edgeSet] :
    N.verts.ncard ≤ 2 * N.edgeSet.toFinset.card := by
  classical
  have hv : N.verts = ↑(N.edgeSet.toFinset.biUnion Sym2.toFinset) := by
    rw [hN.verts_eq_biUnion_edgeSet]
    ext v
    simp [Sym2.mem_toFinset]
  rw [hv, Set.ncard_coe_finset]
  calc _ ≤ ∑ e ∈ N.edgeSet.toFinset, e.toFinset.card := Finset.card_biUnion_le
    _ ≤ ∑ _e ∈ N.edgeSet.toFinset, 2 := by
        refine Finset.sum_le_sum fun e _ => ?_
        rw [Sym2.card_toFinset]
        split_ifs <;> omega
    _ = 2 * N.edgeSet.toFinset.card := by rw [Finset.sum_const, smul_eq_mul, mul_comm]

omit [DecidableEq V] in
open scoped Classical in
lemma card_edges_le_matchingNumber (N : G.Subgraph) (hN : N.IsMatching) :
    (N.edgeSet.toFinset.card : ℝ) ≤ G.matchingNumber := by
  refine le_csSup ⟨(Fintype.card (Sym2 V) : ℝ), ?_⟩ ⟨N, hN, rfl⟩
  rintro _ ⟨M, -, rfl⟩
  show ((M.edgeSet.toFinset.card : ℕ) : ℝ) ≤ (Fintype.card (Sym2 V) : ℝ)
  exact_mod_cast Finset.card_le_univ _

omit [DecidableEq V] in
/-- The matching number is nonnegative. -/
lemma matchingNumber_nonneg (H : SimpleGraph V) [DecidableRel H.Adj] : 0 ≤ H.matchingNumber :=
  Real.sSup_nonneg (by rintro _ ⟨M, -, rfl⟩; positivity)

/-- $\gamma_2(G) \le \mu(G)$ when every degree of $G$ is at least $3$. -/
theorem kDominationNumber_two_le_matchingNumber (hδ : ∀ v, 3 ≤ G.degree v) :
    (G.kDominationNumber 2 : ℝ) ≤ G.matchingNumber := by
  classical
  obtain ⟨D, N, hN, hdom, hcard⟩ := G.exists_twoDominating_le_matching hδ
  have h1 : G.kDominationNumber 2 ≤ D.card := Nat.sInf_le ⟨D, hdom, rfl⟩
  have h2 := G.ncard_verts_le_of_isMatching N hN
  have h3 := G.card_edges_le_matchingNumber N hN
  have h4 : G.kDominationNumber 2 ≤ N.edgeSet.toFinset.card := by omega
  exact (Nat.cast_le.mpr h4).trans h3

open scoped Classical in
/-- $\gamma_2(G) \le \mu(G - T) + |T|$ for every vertex set $T$, when every degree of $G$ is at
least $3$. -/
theorem kDominationNumber_two_le_induce_add (hδ : ∀ v, 3 ≤ G.degree v) (T : Finset V) :
    (G.kDominationNumber 2 : ℝ) ≤ (G.induce (↑Tᶜ : Set V)).matchingNumber + T.card := by
  obtain ⟨D, N, hN, hdom, hcard⟩ := G.exists_twoDominating_le_matching hδ
  set W := (↑Tᶜ : Set V)
  -- the edges of `N` with both ends outside `T`
  let N' : (G.induce W).Subgraph :=
    { verts := {x | ∃ y : W, N.Adj x y}
      Adj := fun x y => N.Adj x y
      adj_sub := fun h => N.adj_sub h
      edge_vert := fun h => ⟨_, h⟩
      symm := ⟨fun _ _ h => N.symm.symm _ _ h⟩ }
  have hN' : N'.IsMatching := by
    rintro x ⟨y, hy⟩
    refine ⟨y, hy, fun y' hy' => ?_⟩
    obtain ⟨w, -, hw⟩ := hN (N.edge_vert hy)
    exact Subtype.ext ((hw _ hy').trans (hw _ hy).symm)
  -- vertices of `N` that are lost: those in `T` and the partners of those in `T`
  set S' : Set V := Subtype.val '' N'.verts
  set Q : Set V := {x | ∃ t ∈ T, N.Adj t x}
  have hcover : N.verts ⊆ S' ∪ (T : Set V) ∪ Q := by
    intro x hx
    obtain ⟨y, hxy, -⟩ := hN hx
    by_cases hxT : x ∈ T
    · exact Or.inl (Or.inr hxT)
    by_cases hyT : y ∈ T
    · exact Or.inr ⟨y, hyT, N.symm.symm _ _ hxy⟩
    · exact Or.inl (Or.inl ⟨⟨x, by simpa [W] using hxT⟩, ⟨⟨y, by simpa [W] using hyT⟩, hxy⟩, rfl⟩)
  have hQ : Q.ncard ≤ T.card := by
    rw [← Set.ncard_coe_finset T]
    have hpick : ∀ x ∈ Q, ∃ t ∈ T, N.Adj t x := fun x hx => hx
    choose! f hfT hfadj using hpick
    refine Set.ncard_le_ncard_of_injOn f (fun x hx => hfT x hx) (fun x hx x' hx' h => ?_)
    have h1 := hfadj x hx
    have h2 := hfadj x' hx'
    rw [h] at h1
    obtain ⟨w, -, hw⟩ := hN (N.edge_vert h2)
    exact (hw _ h1).trans (hw _ h2).symm
  have hS' : S'.ncard = N'.verts.ncard := Set.ncard_image_of_injective _ Subtype.val_injective
  have hV : N.verts.ncard ≤ N'.verts.ncard + T.card + T.card := by
    calc N.verts.ncard ≤ (S' ∪ (T : Set V) ∪ Q).ncard := Set.ncard_le_ncard hcover
      _ ≤ (S' ∪ (T : Set V)).ncard + Q.ncard := Set.ncard_union_le _ _
      _ ≤ S'.ncard + (T : Set V).ncard + Q.ncard := by
          gcongr; exact Set.ncard_union_le _ _
      _ ≤ N'.verts.ncard + T.card + T.card := by
          rw [hS', Set.ncard_coe_finset]; omega
  have h1 : G.kDominationNumber 2 ≤ D.card := Nat.sInf_le ⟨D, hdom, rfl⟩
  have h2 := (G.induce W).ncard_verts_le_of_isMatching N' hN'
  have h3 := (G.induce W).card_edges_le_matchingNumber N' hN'
  have h4 : G.kDominationNumber 2 ≤ N'.edgeSet.toFinset.card + T.card := by omega
  have h5 : (G.kDominationNumber 2 : ℝ) ≤ (N'.edgeSet.toFinset.card : ℝ) + T.card := by
    exact_mod_cast h4
  linarith

end SimpleGraph
