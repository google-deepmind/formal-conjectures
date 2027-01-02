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
# Representation numbers of word-representable graphs

Letters $x$ and $y$ alternate in a word $w$ if deleting all other letters from $w$ leaves
$xyxy\cdots$ or $yxyx\cdots$. A graph $G$ is $k$-representable if there is a word $w$ over its
vertices that contains each vertex exactly $k$ times, such that distinct vertices $x$ and $y$
are adjacent exactly when they alternate in $w$. The multiplicity $k$ is positive. A graph is
word-representable if it is $k$-representable for some $k$. Its representation number is the
least such $k$.

For $n \ge 2$, the crown graph $H_{n,n}$ with an extra vertex adjacent to all others has
$2n + 1$ vertices and representation number $n$ [KP08]. (For $n = 1$ this graph is the path
$P_3$, whose representation number is $2$.) Thus, on its odd orders $N \ge 5$, this
crown-plus-apex family attains $\lfloor N/2 \rfloor$. Every
non-complete word-representable graph on $n$ vertices is $2(n - \kappa)$-representable, where
$\kappa$ is its clique number [HKP16]. Exhaustive searches found no connected graph on $n$
vertices with $4 \le n \le 11$ whose representation number exceeds $\lfloor n/2 \rfloor$:
[AGKZ19] settled $4 \le n \le 9$, and computations reported in
[issue #10173](https://github.com/google-deepmind/formal-conjectures/issues/10173) extended this to
$n = 10$ and $n = 11$. For $n = 10$
([comment](https://github.com/google-deepmind/formal-conjectures/issues/10173#issuecomment-7717135795)),
of the 11,716,571 connected graphs, the maximum representation number is $4$ (attained by $117$
graphs; full distribution recorded in the comments of [OEIS A319490](https://oeis.org/A319490)).
For $n = 11$
([comment](https://github.com/google-deepmind/formal-conjectures/issues/10173#issuecomment-7745762318)),
of the 1,006,700,565 connected graphs, the maximum is $5$, uniquely attained by the crown graph
$H_{5,5}$ plus an apex; these results were verified via explicit uniform words, the CaDiCaL SAT
solver for all 34,152 graphs with representation number at least $4$, and consistency with
[OEIS A319489](https://oeis.org/A319489). Every bipartite graph on $N \ge 9$ vertices has
representation number at most
$\lceil N/4 \rceil$ [CD26].

*References:*
- [Wikipedia](https://en.wikipedia.org/wiki/Word-representable_graph)
- [AGKZ19] Akgün, Ö., Gent, I. P., Kitaev, S. and Zantema, H., *Solving computational problems in
  the theory of word-representable graphs*. J. Integer Seq. 22 (2019), Article 19.2.5.
- [CD26] Colbrook, M. J. and Drysdale, C., *Crown graphs maximise the representation number of
  bipartite graphs*. arXiv:2609.35842 (2026).
- [HKP16] Halldórsson, M. M., Kitaev, S. and Pyatkin, A., *Semi-transitive orientations and
  word-representable graphs*. Discrete Appl. Math. 201 (2016), 164-171.
- [Ki17] Kitaev, S., *A comprehensive introduction to the theory of word-representable graphs*.
  Developments in Language Theory, LNCS 10396 (2017), 36-67.
- [KP08] Kitaev, S. and Pyatkin, A., *On representable graphs*. J. Autom. Lang. Comb. 13 (2008),
  45-54.
-/

@[expose] public section

namespace WordRepresentableGraph

variable {V : Type*} [DecidableEq V]

/-- `G` is `k`-representable, for a positive multiplicity `k`: some word contains each vertex
exactly `k` times, and two distinct vertices are adjacent exactly when they alternate in the
word, that is, when the subword formed by their copies has no two equal consecutive letters.
The positivity requirement excludes the degenerate empty word at `k = 0`. -/
def IsKRepresentable (G : SimpleGraph V) (k : ℕ) : Prop :=
  ∃ w : List V, 0 < k ∧ (∀ v, w.count v = k) ∧
    ∀ x y, x ≠ y → (G.Adj x y ↔ (w.filter fun z ↦ z = x ∨ z = y).IsChain (· ≠ ·))

/-- `G` is word-representable if it is `k`-representable for some `k`. -/
def IsWordRepresentable (G : SimpleGraph V) : Prop :=
  ∃ k, IsKRepresentable G k

/-- Even on an empty vertex type the empty word cannot witness multiplicity zero. -/
@[category test, AMS 5 68]
theorem not_isKRepresentable_zero (G : SimpleGraph V) : ¬ IsKRepresentable G 0 := by
  rintro ⟨_, hk, _⟩
  exact (Nat.lt_irrefl 0) hk

/-- The empty graph on no vertices admits the empty word at every positive multiplicity. -/
@[category test, AMS 5 68]
theorem isKRepresentable_of_isEmpty [IsEmpty V] (G : SimpleGraph V) {k : ℕ} (hk : 0 < k) :
    IsKRepresentable G k :=
  ⟨[], hk, fun v => isEmptyElim v, fun x => isEmptyElim x⟩

/-- Sanity check: the $4$-cycle $0 - 1 - 2 - 3 - 0$ is represented by the word
$0\,1\,3\,0\,2\,3\,1\,2$ [Ki17]. -/
@[category test, AMS 5 68]
theorem isKRepresentable_cycleGraph_four : IsKRepresentable (SimpleGraph.cycleGraph 4) 2 := by
  refine ⟨[0, 1, 3, 0, 2, 3, 1, 2], by norm_num, by decide, ?_⟩
  decide

private def altList (a b : V) : ℕ → List V
  | 0 => []
  | n + 1 => a :: b :: altList a b n

omit [DecidableEq V] in
@[category API, AMS 5 68]
private lemma altList_add (a b : V) (k m : ℕ) :
    altList a b k ++ altList a b m = altList a b (k + m) := by
  induction k with
  | zero => simp [altList]
  | succ k ih => simp [altList, ih, Nat.succ_add]

omit [DecidableEq V] in
@[category API, AMS 5 68]
private lemma altList_isChain {a b : V} (hab : a ≠ b) :
    ∀ k, (altList a b k).IsChain (· ≠ ·)
  | 0 => by simp [altList]
  | 1 => by simp [altList, hab]
  | k + 2 => by
      have ih := altList_isChain hab (k + 1)
      simpa [altList, hab, hab.symm] using ih

omit [DecidableEq V] in
@[category API, AMS 5 68]
private lemma mem_altList_succ {a b : V} (k : ℕ) :
    a ∈ altList a b (k + 1) ∧ b ∈ altList a b (k + 1) := by
  simp [altList]

@[category API, AMS 5 68]
private lemma altList_dedup {a b : V} (hab : a ≠ b) :
    ∀ k, (altList a b (k + 1)).dedup = [a, b]
  | 0 => by simp [altList, hab]
  | k + 1 => by
      have ih := altList_dedup hab k
      obtain ⟨ha, hb⟩ := mem_altList_succ (a := a) (b := b) k
      change (a :: b :: altList a b (k + 1)).dedup = [a, b]
      rw [List.dedup_cons_of_mem (List.mem_cons_of_mem b ha), List.dedup_cons_of_mem hb, ih]

@[category API, AMS 5 68]
private lemma eq_altList_of_isChain_count {x y : V} (hxy : x ≠ y) :
    ∀ (k : ℕ) (l : List V),
      (∀ z ∈ l, z = x ∨ z = y) →
      l.IsChain (· ≠ ·) →
      l.count x = k →
      l.count y = k →
      (∀ h : l ≠ [], l.head h = x) →
      l = altList x y k
  | 0, l, hmem, _, hx, hy, _ => by
      cases l with
      | nil => rfl
      | cons a t =>
          rcases hmem a List.mem_cons_self with rfl | rfl <;>
            simp_all
  | k + 1, l, hmem, hchain, hx, hy, hhead => by
      cases l with
      | nil => simp at hx
      | cons a t =>
          have ha : a = x := by simpa using hhead (by simp)
          subst a
          cases t with
          | nil =>
              simp [hxy] at hy
          | cons b rest =>
              have hb_ne : x ≠ b := (List.isChain_cons_cons.mp hchain).1
              have hb : b = y := by
                rcases hmem b (by simp) with rfl | rfl
                · exact (hb_ne rfl).elim
                · rfl
              subst b
              have hrest_chain : rest.IsChain (· ≠ ·) := by
                have hsub : (y :: rest).IsChain (· ≠ ·) := (List.isChain_cons_cons.mp hchain).2
                cases rest with
                | nil => simp
                | cons c r => exact (List.isChain_cons_cons.mp hsub).2
              have hrest_mem : ∀ z ∈ rest, z = x ∨ z = y :=
                fun z hz ↦ hmem z (by simp [hz])
              have hrest_x : rest.count x = k := by
                simpa [List.count_cons, hxy.symm] using hx
              have hrest_y : rest.count y = k := by
                simpa [List.count_cons, hxy] using hy
              have hrest_head : ∀ h : rest ≠ [], rest.head h = x := by
                intro h
                cases rest with
                | nil => contradiction
                | cons c r =>
                    have hsub : (y :: c :: r).IsChain (· ≠ ·) :=
                      (List.isChain_cons_cons.mp hchain).2
                    have hyc : y ≠ c := (List.isChain_cons_cons.mp hsub).1
                    rcases hrest_mem c List.mem_cons_self with rfl | rfl
                    · rfl
                    · exact (hyc rfl).elim
              have ih := eq_altList_of_isChain_count hxy k rest
                hrest_mem hrest_chain hrest_x hrest_y hrest_head
              simp [altList, ih]

@[category API, AMS 5 68]
private lemma dedup_filter (l : List V) (p : V → Bool) :
    (l.filter p).dedup = l.dedup.filter p := by
  induction l with
  | nil => rfl
  | cons a t ih =>
      by_cases hp : p a
      · by_cases hm : a ∈ t
        · have hm' : a ∈ t.filter p := List.mem_filter.mpr ⟨hm, hp⟩
          simp [hp, hm, hm', ih]
        · have hm' : a ∉ t.filter p := fun h ↦ hm (List.mem_filter.mp h).1
          simp [hp, hm, hm', ih]
      · by_cases hm : a ∈ t <;> simp [hp, hm, ih]

/-- Extending a `k`-representing word by prepending its `dedup` (order of last appearance)
yields a `(k + 1)`-representing word [KP08]. -/
@[category API, AMS 5 68]
theorem IsKRepresentable.succ {G : SimpleGraph V} {k : ℕ}
    (h : IsKRepresentable G k) : IsKRepresentable G (k + 1) := by
  rcases h with ⟨w, hk, hw, hrep⟩
  refine ⟨w.dedup ++ w, Nat.succ_pos k, ?_, ?_⟩
  · intro v
    have hv : v ∈ w := List.count_pos_iff.mp (by rw [hw v]; exact hk)
    rw [List.count_append, hw v, List.count_eq_one_of_mem w.nodup_dedup (List.mem_dedup.mpr hv),
      Nat.add_comm]
  · intro x y hxy
    let p : V → Bool := fun z ↦ decide (z = x ∨ z = y)
    have hfilt : (w.dedup ++ w).filter p = (w.filter p).dedup ++ w.filter p := by
      rw [List.filter_append, dedup_filter]
    have hcount_filter : ∀ (l : List V) (a : V), p a = true → (l.filter p).count a = l.count a := by
      intro l a hpa
      induction l with
      | nil => rfl
      | cons b t ih =>
          by_cases hpb : p b = true
          · rw [List.filter_cons_of_pos hpb, List.count_cons, List.count_cons, ih]
          · have hba : b ≠ a := fun heq ↦ hpb (heq ▸ hpa)
            simp [hpb, ih, hba]
    change G.Adj x y ↔ ((w.dedup ++ w).filter p).IsChain (· ≠ ·)
    rw [hfilt, hrep x y hxy]
    constructor
    · intro hchain
      obtain ⟨m, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (Nat.ne_of_gt hk)
      have hmem : ∀ z ∈ w.filter p, z = x ∨ z = y := by
        intro z hz
        simpa [p] using (List.mem_filter.mp hz).2
      have hcx : (w.filter p).count x = m + 1 := by
        rw [hcount_filter w x (by simp [p]), hw x]
      have hcy : (w.filter p).count y = m + 1 := by
        rw [hcount_filter w y (by simp [p]), hw y]
      have hne : w.filter p ≠ [] := by
        intro hnil
        rw [hnil] at hcx
        simp at hcx
      rcases hmem _ (List.head_mem hne) with hx_eq | hy_eq
      · have heq := eq_altList_of_isChain_count hxy (m + 1) (w.filter p)
          hmem hchain hcx hcy (fun _ ↦ hx_eq)
        rw [heq, altList_dedup hxy m]
        have : [x, y] = altList x y 1 := rfl
        rw [this, altList_add]
        exact altList_isChain hxy _
      · have hmem' : ∀ z ∈ w.filter p, z = y ∨ z = x :=
          fun z hz ↦ (hmem z hz).symm
        have heq := eq_altList_of_isChain_count hxy.symm (m + 1) (w.filter p)
          hmem' hchain hcy hcx (fun _ ↦ hy_eq)
        rw [heq, altList_dedup hxy.symm m]
        have : [y, x] = altList y x 1 := rfl
        rw [this, altList_add]
        exact altList_isChain hxy.symm _
    · intro hchain
      exact (List.isChain_append.mp hchain).2.1

/-- `k`-representability is monotone in `k` [KP08]. -/
@[category API, AMS 5 68]
theorem IsKRepresentable.mono {G : SimpleGraph V} {k k' : ℕ}
    (h : IsKRepresentable G k) (hkk' : k ≤ k') : IsKRepresentable G k' :=
  Nat.le_induction h (fun _ _ ih ↦ ih.succ) k' hkk'

/-- `k`-representability pulls back along any injective vertex map (`comap`). -/
@[category API, AMS 5 68]
theorem IsKRepresentable.comap {W : Type*} [DecidableEq W]
    {G : SimpleGraph V} {k : ℕ} {f : W → V} (hf : Function.Injective f)
    (h : IsKRepresentable G k) : IsKRepresentable (G.comap f) k := by
  classical
  rcases h with ⟨w, hk, hw, hrep⟩
  let g : V → Option W := fun v ↦ if hv : ∃ u, f u = v then some hv.choose else none
  have hg_some : ∀ {v u}, g v = some u ↔ f u = v := by
    intro v u
    dsimp [g]
    constructor
    · intro hgv
      split_ifs at hgv with hv
      · cases hgv
        exact hv.choose_spec
    · intro hfu
      have hv : ∃ u', f u' = v := ⟨u, hfu⟩
      simp only [hv, dite_true, Option.some.injEq]
      exact hf (hv.choose_spec.trans hfu.symm)
  refine ⟨w.filterMap g, hk, ?_, ?_⟩
  · intro u
    have hcount : ∀ l : List V, (l.filterMap g).count u = l.count (f u) := by
      intro l
      induction l with
      | nil => rfl
      | cons a t ih =>
          cases hga : g a with
          | none =>
              have hne : a ≠ f u := fun heq ↦ by
                have := (hg_some (v := a) (u := u)).mpr heq.symm
                simp [hga] at this
              simp [hga, ih, hne]
          | some b =>
              have hfb : f b = a := hg_some.mp hga
              subst hfb
              simp [hga, List.count_cons, ih, hf.eq_iff]
    rw [hcount w, hw (f u)]
  · intro x y hxy
    have hfxy : f x ≠ f y := fun h ↦ hxy (hf h)
    have hfilter_or_w : ∀ (l : List W) (u v : W),
        l.filter (fun z ↦ decide (z = u) || decide (z = v)) =
          l.filter (fun z ↦ z = u ∨ z = v) := by
      intro l u v
      apply List.filter_congr
      intro z _
      by_cases hz : z = u <;> by_cases hz' : z = v <;> simp [hz, hz']
    have hfilter_or_v : ∀ (l : List V) (u v : V),
        l.filter (fun z ↦ decide (z = u) || decide (z = v)) =
          l.filter (fun z ↦ z = u ∨ z = v) := by
      intro l u v
      apply List.filter_congr
      intro z _
      by_cases hz : z = u <;> by_cases hz' : z = v <;> simp [hz, hz']
    have hmap : ∀ l : List V,
        ((l.filterMap g).filter fun z ↦ z = x ∨ z = y).map f =
          l.filter fun z ↦ z = f x ∨ z = f y := by
      intro l
      induction l with
      | nil => rfl
      | cons a t ih =>
          cases hga : g a with
          | none =>
              have hne_x : a ≠ f x := fun heq ↦ by
                have := (hg_some (v := a) (u := x)).mpr heq.symm
                simp [hga] at this
              have hne_y : a ≠ f y := fun heq ↦ by
                have := (hg_some (v := a) (u := y)).mpr heq.symm
                simp [hga] at this
              simp [hga, hne_x, hne_y]
              rw [hfilter_or_w, hfilter_or_v]
              exact ih
          | some b =>
              have hfb : f b = a := hg_some.mp hga
              subst hfb
              by_cases hb : b = x ∨ b = y
              · rcases hb with rfl | rfl <;> simp [hga] <;> rw [hfilter_or_w, hfilter_or_v] <;> exact ih
              · have ha : ¬(f b = f x ∨ f b = f y) := fun h ↦ hb <| by
                  rcases h with h | h <;> [left; right] <;> exact hf h
                push Not at hb ha
                simp [hga, hb.1, hb.2, ha.1, ha.2]
                rw [hfilter_or_w, hfilter_or_v]
                exact ih
    have hchain_map : ∀ l : List W, (l.map f).IsChain (· ≠ ·) ↔ l.IsChain (· ≠ ·) := by
      intro l
      induction l with
      | nil => simp
      | cons a t ih =>
          cases t with
          | nil => simp
          | cons b r =>
              have ih' : (f b :: r.map f).IsChain (· ≠ ·) ↔ (b :: r).IsChain (· ≠ ·) := ih
              simp only [List.map_cons, List.isChain_cons_cons, hf.ne_iff, ih']
    rw [SimpleGraph.comap_adj, hrep (f x) (f y) hfxy, ← hmap w, hchain_map]

/-- Any induced subgraph of a `k`-representable graph is `k`-representable. -/
@[category API, AMS 5 68]
theorem IsKRepresentable.induce {G : SimpleGraph V} {k : ℕ} (s : Set V)
    (h : IsKRepresentable G k) : IsKRepresentable (G.induce s) k :=
  h.comap Subtype.val_injective

/-- Every $1$-representable graph is complete. -/
@[category API, AMS 5 68]
theorem IsKRepresentable.eq_top_of_one {G : SimpleGraph V} (h : IsKRepresentable G 1) :
    G = ⊤ := by
  rcases h with ⟨w, _, hw, hrep⟩
  have hnd : w.Nodup := List.nodup_iff_count_le_one.mpr fun v ↦ (hw v).le
  ext x y
  simp only [SimpleGraph.top_adj]
  exact ⟨G.ne_of_adj, fun hxy ↦ (hrep x y hxy).mpr (hnd.filter _).isChain⟩

/-- Every finite complete graph is $1$-representable. -/
@[category API, AMS 5 68]
theorem isKRepresentable_top [Fintype V] : IsKRepresentable (⊤ : SimpleGraph V) 1 := by
  have hnd : (Finset.univ : Finset V).toList.Nodup := Finset.nodup_toList _
  refine ⟨Finset.univ.toList, Nat.zero_lt_one, ?_, ?_⟩
  · intro v
    exact List.count_eq_one_of_mem hnd (Finset.mem_toList.mpr (Finset.mem_univ v))
  · intro x y hxy
    simp only [SimpleGraph.top_adj]
    exact ⟨fun _ ↦ (hnd.filter _).isChain, fun _ ↦ hxy⟩

/-- Sanity check: the path graph $P_3$ ($0 - 1 - 2$) is $2$-represented by
$1\,0\,2\,1\,2\,0$ (middle vertex $1$). -/
@[category test, AMS 5 68]
theorem isKRepresentable_pathGraph_three : IsKRepresentable (SimpleGraph.pathGraph 3) 2 := by
  refine ⟨[1, 0, 2, 1, 2, 0], by norm_num, by decide, ?_⟩
  intro x y hxy
  fin_cases x <;> fin_cases y <;> simp_all [SimpleGraph.pathGraph_adj]

/-- Sanity check: the path graph $P_3$ is not $1$-representable, because every
$1$-representable graph is complete. -/
@[category test, AMS 5 68]
theorem not_isKRepresentable_pathGraph_three_one :
    ¬ IsKRepresentable (SimpleGraph.pathGraph 3) 1 := by
  intro h
  have htop : SimpleGraph.pathGraph 3 = ⊤ := h.eq_top_of_one
  have hadj : (SimpleGraph.pathGraph 3).Adj 0 2 := by
    rw [htop]
    simp
  exact absurd hadj (by simp [SimpleGraph.pathGraph_adj])

/--
Are there graphs on $n$ vertices whose representation requires more than $\lfloor n/2 \rfloor$
copies of each letter [Ki17]? We ask for a word-representable graph on $n \ge 4$ vertices that is
not $\lfloor n/2 \rfloor$-representable. Small cases are excluded because the edgeless graphs on
$2$ and $3$ vertices already need $2$ copies.
-/
@[category research open, question, AMS 5 68]
theorem representation_number_gt_half :
    ∃ n ≥ 4, ∃ G : SimpleGraph (Fin n),
      IsWordRepresentable G ∧ ¬ IsKRepresentable G (n / 2) := by
  sorry

end WordRepresentableGraph
