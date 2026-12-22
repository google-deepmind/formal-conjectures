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
# The degree–diameter problem

The *degree–diameter problem* asks for the largest number $n(d, k)$ of vertices in a finite simple
undirected graph of maximum degree at most $d$ and diameter at most $k$.

A breadth-first search from any vertex gives the *Moore bound*
$$n(d, k) \leq 1 + d \sum_{i=0}^{k-1} (d - 1)^i.$$
The bound is attained by the complete graphs $K_{d+1}$ (for $k = 1$) and by the odd cycles
$C_{2k+1}$ (for $d = 2$). Apart from these and the trivial case $d = 1$, the only known graphs
attaining the Moore bound are the Petersen graph ($d = 3$, $k = 2$) and the Hoffman–Singleton
graph ($d = 7$, $k = 2$); whether a Moore graph of degree $57$ and diameter $2$ exists is open.
The exact value of $n(d, k)$ is unknown for most pairs $(d, k)$.

*References:*
- [Wikipedia: Degree diameter problem](https://en.wikipedia.org/wiki/Degree_diameter_problem)
- [Wikipedia: List of unsolved problems in mathematics](https://en.wikipedia.org/wiki/List_of_unsolved_problems_in_mathematics)
- M. Miller and J. Širáň, *Moore graphs and beyond: A survey of the degree/diameter problem*,
  Electronic Journal of Combinatorics, Dynamic Survey DS14 (2013).
-/

@[expose] public section

open SimpleGraph

namespace DegreeDiameterProblem

/-- A graph on `Fin n` with maximum degree at most `d` and extended diameter at most `k`. The
finite simple graphs on `Fin n`, for arbitrary `n`, represent all finite simple graphs. Since the
extended diameter of a disconnected graph is `⊤`, the bound `G.ediam ≤ k` also forces `G` to be
connected. -/
def IsDegreeDiameterBounded {n : ℕ} (G : SimpleGraph (Fin n)) (d k : ℕ) : Prop :=
  (∀ v, (G.neighborSet v).ncard ≤ d) ∧ G.ediam ≤ k

/-- The largest number $n(d, k)$ of vertices of a finite simple graph with maximum degree at most
$d$ and diameter at most $k$. -/
noncomputable def degreeDiameterMax (d k : ℕ) : ℕ :=
  sSup {n : ℕ | ∃ G : SimpleGraph (Fin n), IsDegreeDiameterBounded G d k}

/-- The vertices at distance `i` from `v`. -/
@[category API, AMS 5]
noncomputable def level {n : ℕ} (G : SimpleGraph (Fin n)) (v : Fin n) (i : ℕ) : Finset (Fin n) :=
  {w | G.dist v w = i}

@[category API, AMS 5]
theorem mem_level {n : ℕ} {G : SimpleGraph (Fin n)} {v w : Fin n} {i : ℕ} :
    w ∈ level G v i ↔ G.dist v w = i := by
  simp [level]


/-- A shortest path from `v` to a vertex at distance `i ≥ 1` passes through a vertex at distance
`i - 1` that is adjacent to its endpoint. -/
@[category API, AMS 5]
theorem exists_predecessor {n : ℕ} {G : SimpleGraph (Fin n)} (hG : G.Connected) (v : Fin n)
    {w : Fin n} {i : ℕ} (hi : 1 ≤ i) (hw : G.dist v w = i) :
    ∃ u, G.Adj u w ∧ G.dist v u = i - 1 := by
  obtain ⟨p, hp⟩ := hG.exists_walk_length_eq_dist v w
  refine ⟨p.getVert (i - 1), ?_, ?_⟩
  · have h := p.adj_getVert_succ (i := i - 1) (by omega)
    rwa [show i - 1 + 1 = p.length by omega, p.getVert_length] at h
  · have hle : G.dist v (p.getVert (i - 1)) ≤ i - 1 := by
      have := dist_le (p.take (i - 1))
      rw [Walk.take_length] at this
      omega
    by_contra hne
    have hlt : G.dist v (p.getVert (i - 1)) < i - 1 := lt_of_le_of_ne hle hne
    have hadj : G.Adj (p.getVert (i - 1)) w := by
      have h := p.adj_getVert_succ (i := i - 1) (by omega)
      rwa [show i - 1 + 1 = p.length by omega, p.getVert_length] at h
    have := hG.dist_triangle (u := v) (v := p.getVert (i - 1)) (w := w)
    have h1 : G.dist (p.getVert (i - 1)) w = 1 := dist_eq_one_iff_adj.mpr hadj
    omega


@[category API, AMS 5]
theorem Connected.dist_le_of_ediam_le {n : ℕ} {G : SimpleGraph (Fin n)} {k : ℕ}
    (h : G.ediam ≤ k) (u v : Fin n) : G.dist u v ≤ k := by
  have h1 : G.edist u v ≤ k := (ediam_le_iff.mp h) u v
  have h3 : (G.dist u v : ℕ∞) ≤ G.edist u v := natCast_dist_le_edist
  exact_mod_cast h3.trans h1

/-- The Moore bound: a graph with maximum degree at most `d` and diameter at most `k` has at most
`1 + d * ∑_{i < k} (d - 1) ^ i` vertices. -/
@[category API, AMS 5]
theorem card_le_moore {n d k : ℕ} {G : SimpleGraph (Fin n)} (hd : 1 ≤ d)
    (hdeg : ∀ v, (G.neighborSet v).ncard ≤ d) (hdiam : G.ediam ≤ k) :
    n ≤ 1 + d * ∑ i ∈ Finset.range k, (d - 1) ^ i := by
  rcases Nat.eq_zero_or_pos n with rfl | hn
  · simp
  have hne : Nonempty (Fin n) := ⟨⟨0, hn⟩⟩
  have hconn : G.Connected := connected_of_ediam_ne_top (ne_top_of_le_ne_top (ENat.natCast_ne_top k) hdiam)
  set v : Fin n := ⟨0, hn⟩
  -- every vertex is at distance at most `k` from `v`
  have hcover : (Finset.univ : Finset (Fin n)) =
      {v} ∪ (Finset.range k).biUnion (fun i => level G v (i + 1)) := by
    ext w
    simp only [Finset.mem_univ, Finset.mem_union, Finset.mem_singleton, Finset.mem_biUnion,
      Finset.mem_range, mem_level, true_iff]
    rcases Nat.eq_zero_or_pos (G.dist v w) with h0 | hpos
    · left
      rcases (dist_eq_zero_iff_eq_or_not_reachable).mp h0 with h | h
      · exact h.symm
      · exact absurd (hconn v w) h
    · right
      exact ⟨G.dist v w - 1, by have := Connected.dist_le_of_ediam_le hdiam v w; omega, by omega⟩
  have hlev0 : ({v} : Finset (Fin n)).card = 1 := Finset.card_singleton v
  -- level 1
  have hlev1 : (level G v 1).card ≤ d := by
    have hsub : (level G v 1 : Set (Fin n)) ⊆ G.neighborSet v := by
      intro w hw
      have : G.dist v w = 1 := mem_level.mp hw
      exact dist_eq_one_iff_adj.mp this
    have := Set.ncard_le_ncard hsub (Set.toFinite _)
    rw [Set.ncard_coe_finset] at this
    exact this.trans (hdeg v)
  -- later levels
  have hstep : ∀ i, 1 ≤ i → (level G v (i + 1)).card ≤ (d - 1) * (level G v i).card := by
    intro i hi
    classical
    -- choose a predecessor
    let f : Fin n → Fin n := fun w =>
      if h : ∃ u, G.Adj u w ∧ G.dist v u = i then h.choose else w
    have hf : ∀ w ∈ level G v (i + 1), ∃ u, G.Adj u w ∧ G.dist v u = i := by
      intro w hw
      have := exists_predecessor hconn v (w := w) (i := i + 1) (by omega) (mem_level.mp hw)
      simpa using this
    have hf_spec : ∀ w ∈ level G v (i + 1), G.Adj (f w) w ∧ G.dist v (f w) = i := by
      intro w hw
      have hex := hf w hw
      simp only [f, dite_eq_left hex]
      exact hex.choose_spec
    have hmaps : Set.MapsTo f ↑(level G v (i + 1)) ↑(level G v i) := by
      intro w hw
      exact mem_level.mpr (hf_spec w hw).2
    rw [Finset.card_eq_sum_card_fiberwise hmaps]
    have hfib : ∀ u ∈ level G v i, ((level G v (i + 1)).filter (fun w => f w = u)).card ≤ d - 1 := by
      intro u hu
      -- the fibre injects into the neighbours of `u` excluding a predecessor of `u`
      obtain ⟨u', hu'adj, hu'dist⟩ := exists_predecessor hconn v (w := u) (i := i) hi (mem_level.mp hu)
      have hsub : (((level G v (i + 1)).filter (fun w => f w = u)) : Set (Fin n)) ⊆
          G.neighborSet u \ {u'} := by
        intro w hw
        simp only [Finset.coe_filter, Set.mem_ofPred_eq] at hw
        obtain ⟨hw1, hw2⟩ := hw
        have hspec := hf_spec w hw1
        rw [hw2] at hspec
        refine ⟨hspec.1, ?_⟩
        simp only [Set.mem_singleton_iff]
        intro hwu
        have := mem_level.mp hw1
        rw [hwu] at this
        omega
      have hcard := Set.ncard_le_ncard hsub (Set.toFinite _)
      rw [Set.ncard_coe_finset] at hcard
      have hdiff : (G.neighborSet u \ {u'}).ncard = (G.neighborSet u).ncard - 1 := by
        rw [Set.ncard_sdiff_singleton_of_mem (show u' ∈ G.neighborSet u from hu'adj.symm)]
      have hpos : 1 ≤ (G.neighborSet u).ncard := by
        have : u' ∈ G.neighborSet u := hu'adj.symm
        exact (Set.ncard_pos (Set.toFinite _)).mpr ⟨u', this⟩
      have := hdeg u
      omega
    calc ∑ u ∈ level G v i, ((level G v (i + 1)).filter (fun w => f w = u)).card
        ≤ ∑ u ∈ level G v i, (d - 1) := Finset.sum_le_sum hfib
      _ = (d - 1) * (level G v i).card := by rw [Finset.sum_const, smul_eq_mul, mul_comm]
  -- level bound
  have hlevel : ∀ i, (level G v (i + 1)).card ≤ d * (d - 1) ^ i := by
    intro i
    induction i with
    | zero => simpa using hlev1
    | succ j ih =>
      calc (level G v (j + 1 + 1)).card ≤ (d - 1) * (level G v (j + 1)).card := hstep (j + 1) (by omega)
        _ ≤ (d - 1) * (d * (d - 1) ^ j) := Nat.mul_le_mul_left _ ih
        _ = d * (d - 1) ^ (j + 1) := by ring
  calc n = (Finset.univ : Finset (Fin n)).card := by simp
    _ ≤ ({v} : Finset (Fin n)).card + ((Finset.range k).biUnion (fun i => level G v (i + 1))).card := by
      rw [hcover]; exact Finset.card_union_le _ _
    _ ≤ 1 + ∑ i ∈ Finset.range k, (level G v (i + 1)).card := by
      rw [hlev0]; exact Nat.add_le_add_left Finset.card_biUnion_le _
    _ ≤ 1 + ∑ i ∈ Finset.range k, d * (d - 1) ^ i :=
      Nat.add_le_add_left (Finset.sum_le_sum fun i _ => hlevel i) _
    _ = 1 + d * ∑ i ∈ Finset.range k, (d - 1) ^ i := by rw [Finset.mul_sum]


@[category API, AMS 5]
theorem edist_comap_equiv {V W : Type*} (e : V ≃ W) (G : SimpleGraph W) (u v : V) :
    (G.comap e).edist u v = G.edist (e u) (e v) := by
  apply le_antisymm
  · unfold SimpleGraph.edist
    refine le_iInf fun p => ?_
    let q := p.map (SimpleGraph.Iso.comap e G).symm.toHom
    have hq : q.length = p.length := Walk.length_map _ _
    have h2 := edist_le (q.copy (e.symm_apply_apply u) (e.symm_apply_apply v))
    erw [Walk.length_copy, hq] at h2
    exact h2
  · unfold SimpleGraph.edist
    refine le_iInf fun p => ?_
    let q := p.map (SimpleGraph.Iso.comap e G).toHom
    have hq : q.length = p.length := Walk.length_map _ _
    have h2 := edist_le q
    rw [hq] at h2
    exact h2

@[category API, AMS 5]
theorem ediam_comap_equiv {V W : Type*} (e : V ≃ W) (G : SimpleGraph W) :
    (G.comap e).ediam = G.ediam := by
  rw [ediam_eq_iSup_iSup_edist, ediam_eq_iSup_iSup_edist]
  simp_rw [edist_comap_equiv]
  symm
  refine le_antisymm (iSup_le fun u => iSup_le fun v => ?_) (iSup_le fun u => iSup_le fun v => ?_)
  · exact le_iSup_of_le (e.symm u) (le_iSup_of_le (e.symm v) (by simp))
  · exact le_iSup_of_le (e u) (le_iSup_of_le (e v) (le_refl _))

@[category API, AMS 5]
theorem ncard_neighborSet_comap_equiv {V W : Type*} (e : V ≃ W) (G : SimpleGraph W) (v : V) :
    ((G.comap e).neighborSet v).ncard = (G.neighborSet (e v)).ncard := by
  rw [neighborSet_comap]
  exact Set.ncard_preimage_of_injective_subset_range e.injective (by simp)


/-- The Moore bound as a natural number (for `d ≥ 1`). -/
@[category API, AMS 5]
def mooreBound (d k : ℕ) : ℕ := 1 + d * ∑ i ∈ Finset.range k, (d - 1) ^ i

@[category API, AMS 5]
theorem mooreBound_two (k : ℕ) : mooreBound 2 k = 2 * k + 1 := by
  simp [mooreBound]; omega

@[category API, AMS 5]
theorem mooreBound_three_two : mooreBound 3 2 = 10 := by decide

@[category API, AMS 5]
theorem le_degreeDiameterMax {n d k : ℕ} (hd : 1 ≤ d) {G : SimpleGraph (Fin n)}
    (h : IsDegreeDiameterBounded G d k) : n ≤ degreeDiameterMax d k :=
  le_csSup (by
    refine ⟨mooreBound d k, ?_⟩
    rintro m ⟨H, hdeg, hdiam⟩
    exact card_le_moore hd hdeg hdiam) ⟨G, h⟩


@[category API, AMS 5]
theorem degreeDiameterMax_le_moore {d k : ℕ} (hd : 1 ≤ d) :
    degreeDiameterMax d k ≤ mooreBound d k := by
  apply csSup_le
  · refine ⟨1, ⊥, ?_, ?_⟩
    · intro v; simp
    · rw [ediam_eq_zero_of_subsingleton]; exact zero_le
  · rintro n ⟨G, hdeg, hdiam⟩
    exact card_le_moore hd hdeg hdiam

/-! ### Diameter one -/

@[category test, AMS 5]
theorem degreeDiameterMax_one (d : ℕ) (hd : 1 ≤ d) : degreeDiameterMax d 1 = d + 1 := by
  apply le_antisymm
  · have := degreeDiameterMax_le_moore (k := 1) hd
    simp [mooreBound] at this; omega
  · have htop : ((⊤ : SimpleGraph (Fin (d + 1))).ediam) ≤ 1 := by
      have : Nontrivial (Fin (d + 1)) := Fin.nontrivial_iff_two_le.mpr (by omega)
      rw [ediam_top]
    refine le_degreeDiameterMax hd (G := ⊤) ⟨?_, htop⟩
    intro v
    have hsub : (⊤ : SimpleGraph (Fin (d + 1))).neighborSet v ⊆ {v}ᶜ := by
      intro w hw
      exact fun h => (⊤ : SimpleGraph (Fin (d + 1))).ne_of_adj hw h.symm
    have := Set.ncard_le_ncard hsub (Set.toFinite _)
    rw [Set.ncard_compl, Set.ncard_singleton, Nat.card_eq_fintype_card,
      Fintype.card_fin] at this
    omega


/-! ### Degree two -/

@[category API, AMS 5]
theorem cycleGraph_edist_add (k : ℕ) : ∀ (m : ℕ) (hm : m ≤ k) (a : Fin (2 * k + 1)),
    (cycleGraph (2 * k + 1)).edist a (a + ⟨m, by omega⟩) ≤ m := by
  intro m
  induction m with
  | zero => intro _ a; simp
  | succ j ih =>
    intro hm a
    have hjk : j + 1 < 2 * k + 1 := by omega
    have hsucc : (a + ⟨j + 1, hjk⟩ : Fin (2 * k + 1)) = (a + ⟨j, by omega⟩) + 1 := by
      apply Fin.ext
      simp [Fin.add_def, Nat.add_mod_mod]
      ring_nf
    have hadj : (cycleGraph (2 * k + 1)).Adj (a + ⟨j, by omega⟩) (a + ⟨j + 1, hjk⟩) := by
      rw [cycleGraph_adj', hsucc]
      right
      have hk : 0 < k := by omega
      simp [Nat.mod_eq_of_lt (show 1 < 2 * k + 1 by omega)]
    have h1 := ih (by omega) a
    have h2 : (cycleGraph (2 * k + 1)).edist (a + ⟨j, by omega⟩) (a + ⟨j + 1, hjk⟩) ≤ 1 := by
      have := edist_le (Walk.cons hadj Walk.nil)
      simpa using this
    have h3 := SimpleGraph.edist_triangle (G := cycleGraph (2 * k + 1)) (u := a)
      (v := a + ⟨j, by omega⟩) (w := a + ⟨j + 1, hjk⟩)
    calc (cycleGraph (2 * k + 1)).edist a (a + ⟨j + 1, hjk⟩)
        ≤ (cycleGraph (2 * k + 1)).edist a (a + ⟨j, by omega⟩) +
          (cycleGraph (2 * k + 1)).edist (a + ⟨j, by omega⟩) (a + ⟨j + 1, hjk⟩) := h3
      _ ≤ (j : ℕ∞) + 1 := add_le_add h1 h2
      _ = ((j + 1 : ℕ) : ℕ∞) := by push_cast; rfl

/-- Going `t` steps forward or `n - t` steps backward: one of them has length at most `k`. -/
@[category API, AMS 5]
theorem cycleGraph_ediam_le (k : ℕ) : (cycleGraph (2 * k + 1)).ediam ≤ k := by
  rw [ediam_le_iff]
  intro a b
  set t := (b - a).val with ht
  have hba : b = a + (b - a) := by simp
  by_cases htk : t ≤ k
  · have := cycleGraph_edist_add k t htk a
    have hbt : (⟨t, by have := (b - a).isLt; omega⟩ : Fin (2 * k + 1)) = b - a := Fin.ext rfl
    rw [hbt, ← hba] at this
    exact this.trans (by exact_mod_cast htk)
  · -- go backward: a = b + (a - b), and (a - b).val = 2 * k + 1 - t
    have htlt : t < 2 * k + 1 := (b - a).isLt
    have hback : (a - b).val = 2 * k + 1 - t := by
      have ht' : t = (2 * k + 1 - a.val + b.val) % (2 * k + 1) := by rw [ht, Fin.sub_def]
      rw [show (a - b).val = (2 * k + 1 - b.val + a.val) % (2 * k + 1) from congrArg Fin.val (Fin.sub_def (a := a) (b := b))]
      have ha := a.isLt
      have hb := b.isLt
      have hmod : ∀ x, x < 2 * (2 * k + 1) → x % (2 * k + 1) = if x < 2 * k + 1 then x else x - (2 * k + 1) := by
        intro x hx
        split_ifs with h
        · exact Nat.mod_eq_of_lt h
        · rw [Nat.mod_eq_sub_mod (by omega), Nat.mod_eq_of_lt (by omega)]
      rw [hmod _ (by omega)] at ht'
      rw [hmod _ (by omega)]
      split_ifs at ht' ⊢ <;> omega
    have hle : (a - b).val ≤ k := by omega
    have := cycleGraph_edist_add k (a - b).val hle b
    have hbt : (⟨(a - b).val, by have := (a - b).isLt; omega⟩ : Fin (2 * k + 1)) = a - b := Fin.ext rfl
    rw [hbt] at this
    have hab : b + (a - b) = a := by simp
    rw [hab, SimpleGraph.edist_comm] at this
    exact this.trans (by exact_mod_cast hle)


@[category API, AMS 5]
theorem cycleGraph_neighborSet_ncard_le (k : ℕ) (v : Fin (2 * k + 1)) :
    ((cycleGraph (2 * k + 1)).neighborSet v).ncard ≤ 2 := by
  rcases k with _ | k
  · have hempty : (cycleGraph (2 * 0 + 1)).neighborSet v = ∅ := by
      ext w
      simp only [mem_neighborSet, Set.mem_empty_iff_false, iff_false]
      intro h
      have : Subsingleton (Fin (2 * 0 + 1)) := ⟨fun x y => Fin.ext (by omega)⟩
      exact (cycleGraph (2 * 0 + 1)).ne_of_adj h (Subsingleton.elim _ _)
    rw [hempty]; simp
  · have hset : (cycleGraph (2 * (k + 1) + 1)).neighborSet v =
        {v - 1, v + 1} := cycleGraph_neighborSet (n := 2 * k + 1)
    rw [hset]
    exact (Set.ncard_insert_le _ _).trans (by simp)

@[category test, AMS 5]
theorem degreeDiameterMax_two (k : ℕ) : degreeDiameterMax 2 k = 2 * k + 1 := by
  apply le_antisymm
  · have := degreeDiameterMax_le_moore (d := 2) (k := k) (by omega)
    rwa [mooreBound_two] at this
  · refine le_degreeDiameterMax (by omega) (G := cycleGraph (2 * k + 1)) ⟨?_, ?_⟩
    · exact cycleGraph_neighborSet_ncard_le k
    · exact cycleGraph_ediam_le k


/-! ### The Petersen graph -/

@[category API, AMS 5]
theorem petersen_neighborSet_ncard (v : PetersenVertex) : (petersenGraph.neighborSet v).ncard = 3 := by
  rw [ncard_neighborSet]
  exact petersenGraph_degree v

/-- In the Petersen graph, two distinct non-adjacent vertices have a common neighbour: the
complement of their union. -/
@[category API, AMS 5]
theorem petersen_edist_le_two (u v : PetersenVertex) : petersenGraph.edist u v ≤ 2 := by
  by_cases huv : u = v
  · subst huv; simp
  by_cases hadj : petersenGraph.Adj u v
  · have := edist_le (Walk.cons hadj Walk.nil)
    exact this.trans (by simp)
  · -- `u` and `v` intersect, and their union has three elements
    have hnd : ¬ Disjoint u.1 v.1 := hadj
    obtain ⟨x, hxu, hxv⟩ := Finset.not_disjoint_iff.mp hnd
    have hcard : (u.1 ∪ v.1).card = 3 := by
      have h := Finset.card_union_add_card_inter u.1 v.1
      have hi : 1 ≤ (u.1 ∩ v.1).card := Finset.card_pos.mpr ⟨x, Finset.mem_inter.mpr ⟨hxu, hxv⟩⟩
      have hi2 : (u.1 ∩ v.1).card ≤ 1 := by
        by_contra hgt
        push Not at hgt
        have : u.1 ∩ v.1 = u.1 := Finset.eq_of_subset_of_card_le Finset.inter_subset_left (by rw [u.2]; omega)
        have h2 : u.1 ∩ v.1 = v.1 := Finset.eq_of_subset_of_card_le Finset.inter_subset_right (by rw [v.2]; omega)
        exact huv (Subtype.ext (this.symm.trans h2))
      rw [u.2, v.2] at h
      omega
    have hc : ((u.1 ∪ v.1)ᶜ).card = 2 := by
      rw [Finset.card_compl, hcard, Fintype.card_fin]
    let w : PetersenVertex := ⟨(u.1 ∪ v.1)ᶜ, hc⟩
    have huw : petersenGraph.Adj u w := by
      show Disjoint u.1 (u.1 ∪ v.1)ᶜ
      rw [show Disjoint u.1 ((u.1 ∪ v.1)ᶜ) ↔ u.1 ⊆ (u.1 ∪ v.1)ᶜᶜ from Finset.subset_compl_iff_disjoint_right.symm, compl_compl]
      exact Finset.subset_union_left
    have hwv : petersenGraph.Adj w v := by
      show Disjoint (u.1 ∪ v.1)ᶜ v.1
      rw [show Disjoint ((u.1 ∪ v.1)ᶜ) v.1 ↔ v.1 ⊆ (u.1 ∪ v.1)ᶜᶜ from Finset.subset_compl_iff_disjoint_left.symm, compl_compl]
      exact Finset.subset_union_right
    have := edist_le (Walk.cons huw (Walk.cons hwv Walk.nil))
    exact this.trans (by simp)

@[category API, AMS 5]
theorem petersen_ediam_le_two : petersenGraph.ediam ≤ 2 :=
  ediam_le_iff.mpr petersen_edist_le_two


/-- The Petersen graph transported to `Fin 10`. -/
@[category API, AMS 5]
noncomputable def petersenFin : SimpleGraph (Fin 10) :=
  petersenGraph.comap (Fintype.equivFinOfCardEq card_petersenVertex).symm

@[category test, AMS 5]
theorem degreeDiameterMax_three_two : degreeDiameterMax 3 2 = 10 := by
  apply le_antisymm
  · have := degreeDiameterMax_le_moore (d := 3) (k := 2) (by omega)
    rwa [mooreBound_three_two] at this
  · refine le_degreeDiameterMax (by omega) (G := petersenFin) ⟨?_, ?_⟩
    · intro v
      rw [petersenFin, ncard_neighborSet_comap_equiv, petersen_neighborSet_ncard]
    · rw [petersenFin, ediam_comap_equiv]
      exact petersen_ediam_le_two


/-- The answer to the degree–diameter problem. -/
def degree_diameter_problem.answer : ℕ → ℕ → ℕ := sorry

/--
**The degree–diameter problem.** What is the largest number $n(d, k)$ of vertices of a finite
simple undirected graph with maximum degree at most $d$ and diameter at most $k$?
-/
@[category research open, question value, AMS 5]
theorem degree_diameter_problem (d k : ℕ) (hd : 1 ≤ d) (hk : 1 ≤ k) :
    degreeDiameterMax d k = degree_diameter_problem.answer d k := by
  sorry

end DegreeDiameterProblem
