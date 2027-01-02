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

public import FormalConjecturesUtil

/-!
# Written on the Wall II - Conjecture 199

**Verbatim statement (WOWII #199, status O):**
> If G is a simple connected graph with n > 1 such that tree(G) - 2 ≤ κ(G), then G has a Hamiltonian path.

**Source:** http://cms.uhd.edu/faculty/delavinae/research/wowII/all.html#conj199


*Reference:*
[E. DeLaVina, Written on the Wall II, Conjectures of Graffiti.pc](http://cms.dt.uh.edu/faculty/delavinae/research/wowII/)
-/

@[expose] public section

namespace WrittenOnTheWallII.GraphConjecture199

open SimpleGraph

variable {α : Type*} [Fintype α] [DecidableEq α] [Nontrivial α]

/--
WOWII [Conjecture 199](http://cms.dt.uh.edu/faculty/delavinae/research/wowII/)

For a simple connected graph `G`, if `tree(G) - 2 ≤ κ(G)`, then `G` has a Hamiltonian path.
The nontrivial vertex type encodes the source assumption $n > 1$.
Here `tree(G)` is the number of vertices in a largest induced tree and
`κ(G) = vertexConnectivity G` is the vertex connectivity of `G`.
-/
@[category research open, AMS 5]
theorem conjecture199 (G : SimpleGraph α) (h : G.Connected)
    (hκ : largestInducedTreeSize G - 2 ≤ vertexConnectivity G) :
    ∃ a b : α, ∃ p : G.Walk a b, p.IsHamiltonian := by
  sorry


/-! ## The case `κ(G) ≤ 1`

If `κ(G) ≤ 1`, the hypothesis forces `tree(G) ≤ 3`. A connected graph whose induced trees
have at most three vertices has no independent set of size three (otherwise it contains an
induced path or an induced claw on four vertices), and a connected graph with no independent
set of size three has a Hamiltonian path (longest-path rotation). -/

namespace conjecture199

variable {G : SimpleGraph α}

omit [Fintype α] [DecidableEq α] [Nontrivial α] in
lemma isTree_induce_singleton (x : α) : (G.induce (({x} : Finset α) : Set α)).IsTree := by
  have hs : ((({x} : Finset α)) : Set α) = {x} := by simp
  rw [hs]
  let : Nonempty ↥({x} : Set α) := ⟨⟨x, by simp⟩⟩
  let : Subsingleton ↥({x} : Set α) := ⟨fun a b => by
    apply Subtype.ext
    have ha : (a : α) = x := Set.mem_singleton_iff.mp a.property
    have hb : (b : α) = x := Set.mem_singleton_iff.mp b.property
    exact ha.trans hb.symm⟩
  exact IsTree.of_subsingleton

omit [Fintype α] [Nontrivial α] in
lemma isTree_insert {s : Finset α} {z a : α} (hT : (G.induce (s : Set α)).IsTree)
    (hz : z ∉ s) (ha : a ∈ s) (hza : G.Adj z a) (hno : ∀ b ∈ s, b ≠ a → ¬ G.Adj z b) :
    (G.induce ((insert z s : Finset α) : Set α)).IsTree :=
  IsTree.induce_insert_of_unique_adj hT hz ha hza fun b hb hzb => by
    by_contra h
    exact hno b hb h hzb

omit [Nontrivial α] in
/-- An induced path on four vertices `a - b - c - d` is an induced tree. -/
lemma four_le_of_P4 {a b c d : α} (hab : G.Adj a b) (hbc : G.Adj b c) (hcd : G.Adj c d)
    (hac : ¬ G.Adj a c) (had : ¬ G.Adj a d) (hbd : ¬ G.Adj b d) :
    4 ≤ largestInducedTreeSize G := by
  have hab' : a ≠ b := hab.ne
  have hbc' : b ≠ c := hbc.ne
  have hcd' : c ≠ d := hcd.ne
  have hac' : a ≠ c := by rintro rfl; exact had hcd
  have had' : a ≠ d := by rintro rfl; exact hac hcd.symm
  have hbd' : b ≠ d := by rintro rfl; exact had hab
  have h1 := isTree_insert (isTree_induce_singleton (G := G) a) (z := b) (a := a)
    (by simpa using hab'.symm) (by simp) hab.symm (by simp)
  have h2 := isTree_insert h1 (z := c) (a := b)
    (by simp [hbc'.symm, hac'.symm]) (by simp) hbc.symm
    (by intro x hx hxb; simp at hx; rcases hx with rfl | rfl
        · exact (hxb rfl).elim
        · exact fun h => hac h.symm)
  have h3 := isTree_insert h2 (z := d) (a := c)
    (by simp [hcd'.symm, hbd'.symm, had'.symm]) (by simp) hcd.symm
    (by intro x hx hxc; simp at hx; rcases hx with rfl | rfl | rfl
        · exact (hxc rfl).elim
        · exact fun h => hbd h.symm
        · exact fun h => had h.symm)
  have := card_le_largestInducedTreeSize h3
  rwa [Finset.card_insert_of_notMem (by simp [hcd'.symm, hbd'.symm, had'.symm]),
    Finset.card_insert_of_notMem (by simp [hbc'.symm, hac'.symm]),
    Finset.card_insert_of_notMem (by simpa using hab'.symm), Finset.card_singleton] at this

omit [Nontrivial α] in
/-- An induced claw (a center `w` with three pairwise non-adjacent leaves) is an induced tree. -/
lemma four_le_of_claw {w x y z : α} (hx : G.Adj w x) (hy : G.Adj w y) (hz : G.Adj w z)
    (hxy : x ≠ y) (hxz : x ≠ z) (hyz : y ≠ z)
    (nxy : ¬ G.Adj x y) (nxz : ¬ G.Adj x z) (nyz : ¬ G.Adj y z) :
    4 ≤ largestInducedTreeSize G := by
  have hwx : w ≠ x := hx.ne
  have hwy : w ≠ y := hy.ne
  have hwz : w ≠ z := hz.ne
  have h1 := isTree_insert (isTree_induce_singleton (G := G) w) (z := x) (a := w)
    (by simpa using hwx.symm) (by simp) hx.symm (by simp)
  have h2 := isTree_insert h1 (z := y) (a := w)
    (by simp [hxy.symm, hwy.symm]) (by simp) hy.symm
    (by intro v hv hvw; simp at hv; rcases hv with rfl | rfl
        · exact fun h => nxy h.symm
        · exact (hvw rfl).elim)
  have h3 := isTree_insert h2 (z := z) (a := w)
    (by simp [hyz.symm, hxz.symm, hwz.symm]) (by simp) hz.symm
    (by intro v hv hvw; simp at hv; rcases hv with rfl | rfl | rfl
        · exact fun h => nyz h.symm
        · exact fun h => nxz h.symm
        · exact (hvw rfl).elim)
  have := card_le_largestInducedTreeSize h3
  rwa [Finset.card_insert_of_notMem (by simp [hyz.symm, hxz.symm, hwz.symm]),
    Finset.card_insert_of_notMem (by simp [hxy.symm, hwy.symm]),
    Finset.card_insert_of_notMem (by simpa using hwx.symm), Finset.card_singleton] at this

omit [Nontrivial α] in
/-- If `tree(G) ≤ 3`, two distinct non-adjacent vertices joined by a walk have a common
neighbor: otherwise a shortest connection contains an induced path on four vertices. -/
lemma exists_common_neighbor (ht : largestInducedTreeSize G ≤ 3) :
    ∀ (n : ℕ) {u v : α} (p : G.Walk u v), p.length = n → u ≠ v → ¬ G.Adj u v →
      ∃ w, G.Adj u w ∧ G.Adj w v := by
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
  intro u v p hp huv nuv
  cases p with
  | nil => exact (huv rfl).elim
  | @cons _ a _ hua q =>
    by_cases hav : a = v
    · subst hav; exact (nuv hua).elim
    by_cases hadj : G.Adj a v
    · exact ⟨a, hua, hadj⟩
    obtain ⟨b, hab, hbv⟩ := ih q.length (by simp at hp; omega) q rfl hav hadj
    by_cases hub : G.Adj u b
    · exact ⟨b, hub, hbv⟩
    have := four_le_of_P4 hua hab hbv hub nuv hadj
    omega

omit [Nontrivial α] in
/-- If `G` is connected and `tree(G) ≤ 3`, then `G` has no independent set of size three. -/
lemma no_independent_triple (hconn : G.Connected) (ht : largestInducedTreeSize G ≤ 3)
    {x y z : α} (hxy : x ≠ y) (hxz : x ≠ z) (hyz : y ≠ z)
    (nxy : ¬ G.Adj x y) (nxz : ¬ G.Adj x z) (nyz : ¬ G.Adj y z) : False := by
  have cn : ∀ {u v : α}, u ≠ v → ¬ G.Adj u v → ∃ w, G.Adj u w ∧ G.Adj w v := fun {u v} h n =>
    exists_common_neighbor ht _ (hconn.preconnected u v).some rfl h n
  obtain ⟨w, hxw, hwy⟩ := cn hxy nxy
  by_cases hwz : G.Adj w z
  · have := four_le_of_claw hxw.symm hwy hwz hxy hxz hyz nxy nxz nyz; omega
  obtain ⟨w', hxw', hw'z⟩ := cn hxz nxz
  by_cases hw'y : G.Adj w' y
  · have := four_le_of_claw hxw'.symm hw'y hw'z hxy hxz hyz nxy nxz nyz; omega
  by_cases hww' : G.Adj w w'
  · -- induced path y - w - w' - z
    have := four_le_of_P4 hwy.symm hww' hw'z (fun h => hw'y h.symm) nyz hwz
    omega
  · -- induced path y - w - x - w'
    have := four_le_of_P4 hwy.symm hxw.symm hxw' (fun h => nxy h.symm)
      (fun h => hw'y h.symm) hww'
    omega

omit [Fintype α] [Nontrivial α] in
/-- One extension step of the longest-path argument: in a connected graph with no independent
set of size three, a path that misses a vertex can be replaced by a longer path. -/
lemma exists_longer_path (hconn : G.Connected)
    (h3 : ∀ x y z : α, x ≠ y → x ≠ z → y ≠ z → ¬ G.Adj x y → ¬ G.Adj x z → ¬ G.Adj y z → False)
    {a b : α} (p : G.Walk a b) (hp : p.IsPath) {w : α} (hw : w ∉ p.support) :
    ∃ (a' b' : α) (q : G.Walk a' b'), q.IsPath ∧ p.support.length < q.support.length := by
  -- an edge `v x` leaving the support of `p`
  obtain ⟨d, -, hd1, hd2⟩ := ((hconn.preconnected a w).some).exists_boundary_dart
    {v | v ∈ p.support} p.start_mem_support hw
  have hvx : G.Adj d.fst d.snd := d.adj
  have hv : d.fst ∈ p.support := hd1
  have hx : d.snd ∉ p.support := hd2
  generalize d.fst = v at hvx hv
  generalize d.snd = x at hvx hx
  -- `x` adjacent to an endpoint: extend at that end
  by_cases hxa : G.Adj x a
  · exact ⟨x, b, Walk.cons hxa p, hp.cons hx, by simp⟩
  by_cases hxb : G.Adj x b
  · exact ⟨x, a, Walk.cons hxb p.reverse, hp.reverse.cons (by simpa using hx), by simp⟩
  have hva : a ≠ v := by rintro rfl; exact hxa hvx.symm
  have hvb : v ≠ b := by rintro rfl; exact hxb hvx.symm
  have hab : a ≠ b := by
    rintro rfl
    rw [Walk.nil_iff_support_eq.mp (Walk.isPath_iff_nil.mp hp)] at hv
    simp at hv
    exact hva hv.symm
  have hxa' : x ≠ a := fun h => hx (h ▸ p.start_mem_support)
  have hxb' : x ≠ b := fun h => hx (h ▸ p.end_mem_support)
  -- the endpoints are adjacent, otherwise `a, b, x` is an independent triple
  have hadj : G.Adj a b := by
    by_contra nab
    exact h3 a b x hab hxa'.symm hxb'.symm nab (fun h => hxa h.symm) (fun h => hxb h.symm)
  -- rotate: `x, v, (p from v to b), a, (p from a to the vertex before v)`
  let q1 := p.takeUntil v hv
  let q2 := p.dropUntil v hv
  have hq1 : ¬ q1.Nil := Walk.not_nil_of_ne hva
  let W := Walk.cons hvx.symm (q2.append (Walk.cons hadj.symm q1.dropLast))
  have hsW : W.support = x :: (q2.support ++ q1.dropLast.support) := by
    simp [W, Walk.support_append]
  have hs1 : q1.dropLast.support ++ [v] = q1.support := Walk.support_dropLast_concat hq1
  have hs : q1.support ++ q2.support.tail = p.support := by
    rw [← Walk.support_append, Walk.take_spec]
  have hq2 : q2.support = v :: q2.support.tail := (Walk.cons_tail_support _).symm
  have hperm : (q2.support ++ q1.dropLast.support).Perm p.support := by
    rw [← hs, ← hs1, hq2]
    simpa using (List.perm_append_comm (l₁ := v :: q2.support.tail) (l₂ := q1.dropLast.support))
  refine ⟨x, _, W, Walk.IsPath.mk' ?_, ?_⟩
  · rw [hsW]
    exact List.nodup_cons.mpr ⟨fun h => hx (hperm.mem_iff.mp h),
      hperm.nodup_iff.mpr hp.support_nodup⟩
  · rw [hsW, List.length_cons, hperm.length_eq]
    omega

omit [Nontrivial α] in
/-- A connected graph with no independent set of size three has a Hamiltonian path. -/
lemma exists_isHamiltonian_of_no_independent_triple (hconn : G.Connected)
    (h3 : ∀ x y z : α, x ≠ y → x ≠ z → y ≠ z → ¬ G.Adj x y → ¬ G.Adj x z → ¬ G.Adj y z → False) :
    ∃ a b : α, ∃ p : G.Walk a b, p.IsHamiltonian := by
  have key : ∀ k : ℕ, ∃ (a b : α) (p : G.Walk a b),
      p.IsPath ∧ (k ≤ p.support.length ∨ ∀ w, w ∈ p.support) := by
    intro k
    induction k with
    | zero =>
      obtain ⟨v⟩ := hconn.nonempty
      exact ⟨v, v, Walk.nil, Walk.IsPath.nil, Or.inl (Nat.zero_le _)⟩
    | succ k ih =>
      obtain ⟨a, b, p, hp, hk⟩ := ih
      by_cases hall : ∀ w, w ∈ p.support
      · exact ⟨a, b, p, hp, Or.inr hall⟩
      simp only [not_forall] at hall
      obtain ⟨w, hw⟩ := hall
      have hk' : k ≤ p.support.length := hk.resolve_right fun h => hw (h w)
      obtain ⟨a', b', q, hq, hlt⟩ := exists_longer_path hconn h3 p hp hw
      exact ⟨a', b', q, hq, Or.inl (by omega)⟩
  obtain ⟨a, b, p, hp, h⟩ := key (Fintype.card α + 1)
  refine ⟨a, b, p, hp.isHamiltonian_iff.mpr ?_⟩
  rcases h with h | h
  · have := hp.support_nodup.length_le_card
    omega
  · exact h

end conjecture199

omit [Nontrivial α] in
/--
A connected graph whose induced trees all have at most three vertices has a Hamiltonian path.
-/
@[category research solved, AMS 5]
theorem conjecture199.variants.largestInducedTreeSize_le_three (G : SimpleGraph α)
    (h : G.Connected) (ht : largestInducedTreeSize G ≤ 3) :
    ∃ a b : α, ∃ p : G.Walk a b, p.IsHamiltonian :=
  conjecture199.exists_isHamiltonian_of_no_independent_triple h
    fun _ _ _ hxy hxz hyz nxy nxz nyz =>
      conjecture199.no_independent_triple h ht hxy hxz hyz nxy nxz nyz

omit [Nontrivial α] in
/--
Conjecture 199 holds when `κ(G) ≤ 1`: the hypothesis then gives `tree(G) ≤ 3`.
-/
@[category research solved, AMS 5]
theorem conjecture199.variants.vertexConnectivity_le_one (G : SimpleGraph α) (h : G.Connected)
    (hκ1 : vertexConnectivity G ≤ 1)
    (hκ : largestInducedTreeSize G - 2 ≤ vertexConnectivity G) :
    ∃ a b : α, ∃ p : G.Walk a b, p.IsHamiltonian :=
  conjecture199.variants.largestInducedTreeSize_le_three G h (by omega)

-- Sanity checks

/-- The `largestInducedTreeSize` is nonneg. -/
@[category test, AMS 5]
example (G : SimpleGraph (Fin 3)) : 0 ≤ largestInducedTreeSize G := Nat.zero_le _

/-- The empty graph has vertex connectivity zero. -/
@[category test, AMS 5]
theorem vertexConnectivity_empty : vertexConnectivity (⊥ : SimpleGraph (Fin 0)) = 0 := by
  simp

/-- A single vertex has vertex connectivity zero. -/
@[category test, AMS 5]
theorem vertexConnectivity_singleton : vertexConnectivity (⊤ : SimpleGraph (Fin 1)) = 0 := by
  simp

/-- Two isolated vertices have vertex connectivity zero. -/
@[category test, AMS 5]
theorem vertexConnectivity_disconnected : vertexConnectivity (⊥ : SimpleGraph (Fin 2)) = 0 := by
  exact vertexConnectivity_eq_zero_of_not_connected _ not_connected_bot

/-- The complete graph on three vertices has vertex connectivity two. -/
@[category test, AMS 5]
theorem vertexConnectivity_complete_three : vertexConnectivity (⊤ : SimpleGraph (Fin 3)) = 2 := by
  classical
  rw [vertexConnectivity, ite_eq_right (by decide)]
  apply le_antisymm
  · exact csInf_le' ⟨{0, 1}, by decide, Or.inr (by decide)⟩
  · refine le_csInf ?_ ?_
    · exact ⟨2, {0, 1}, by decide, Or.inr (by decide)⟩
    · rintro k ⟨S, rfl, hS⟩
      exact (by decide +kernel : ∀ S : Finset (Fin 3),
        (¬((⊤ : SimpleGraph (Fin 3)).induce ((S : Set (Fin 3))ᶜ)).Connected ∨
          S.card = Fintype.card (Fin 3) - 1) → 2 ≤ S.card) S hS

end WrittenOnTheWallII.GraphConjecture199
