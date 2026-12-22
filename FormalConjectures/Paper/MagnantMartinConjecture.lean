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
# The Magnant–Martin path-cover conjecture

In 2009, Colton Magnant and Daniel M. Martin [MM09] conjectured that the vertex set of every
$d$-regular simple graph $G$ on $n$ vertices can be partitioned into at most $n / (d + 1)$
vertex-disjoint paths.

The bound is best possible, as shown by a disjoint union of copies of $K_{d+1}$, each of which
requires at least one path. Magnant and Martin [MM09] proved the conjecture for $d \le 5$,
Feghali, Johnson, and Paulusma [FJP16] proved it for $d = 6$, and Gruslys and Letzter [GL21]
proved it when $d = \Omega(n)$ (in fact partitioning $V(G)$ into cycles). The general conjecture
remains open.

*References:*
- [MM09] C. Magnant and D. M. Martin, *A note on the path cover number of regular graphs*,
  Australas. J. Combin. **43** (2009), 211–217.
- [FJP16] C. Feghali, M. Johnson, and D. Paulusma, *Kempe equivalence of colourings of cubic
  graphs*, European J. Combin. **59** (2017), 1–10; and *Path partitions of 6-regular graphs*,
  arXiv:1602.07855 (2016).
- [GL21] V. Gruslys and S. Letzter, *Cycle partitions of regular graphs*, Combin. Probab. Comput.
  **30** (2021), 526–549. arXiv:1808.00851.
-/

@[expose] public section

namespace MagnantMartinConjecture

open SimpleGraph

/-- A list of vertices forms a *path* in a simple graph `G` if it is nonempty, has no repeated
vertices, and consecutive entries are adjacent in `G`. -/
def IsVertexPath {V : Type*} (G : SimpleGraph V) (L : List V) : Prop :=
  L ≠ [] ∧ L.Nodup ∧ L.IsChain G.Adj

/-- A simple graph `G` admits a *vertex-disjoint path partition* into `k` paths if there are `k`
pairwise vertex-disjoint paths in `G` whose union covers all vertices of `G`. -/
def HasPathPartition {V : Type*} (G : SimpleGraph V) (k : ℕ) : Prop :=
  ∃ P : Fin k → List V,
    (∀ i, IsVertexPath G (P i)) ∧
    (∀ i j, i ≠ j → List.Disjoint (P i) (P j)) ∧
    (∀ v : V, ∃ i, v ∈ P i)

/--
**Magnant–Martin conjecture** (Magnant–Martin, 2009):
The vertex set of every $d$-regular finite simple graph $G$ on $n$ vertices can be partitioned into
$k$ vertex-disjoint paths with $k \cdot (d + 1) \le n$ (equivalently, at most $n / (d + 1)$
vertex-disjoint paths).
-/
@[category research open, AMS 5]
theorem magnant_martin_conjecture {V : Type*} [Fintype V]
    (G : SimpleGraph V) [DecidableRel G.Adj] (d : ℕ) (hreg : G.IsRegularOfDegree d) :
    ∃ k : ℕ, k * (d + 1) ≤ Fintype.card V ∧ HasPathPartition G k := by
  sorry

/-- Every path partition of a finite graph into `k` paths satisfies `k ≤ Fintype.card V`. -/
@[category API, AMS 5]
theorem hasPathPartition_le_card {V : Type*} [Fintype V] {G : SimpleGraph V} {k : ℕ}
    (h : HasPathPartition G k) : k ≤ Fintype.card V := by
  rcases h with ⟨P, hpath, hdisj, _⟩
  let f : Fin k → V := fun i => (P i).head (hpath i).1
  have hfinj : Function.Injective f := by
    intro i j hij
    by_contra hne
    have hi : f i ∈ P i := List.head_mem (hpath i).1
    have hj : f i ∈ P j := by
      rw [hij]
      exact List.head_mem (hpath j).1
    exact hdisj i j hne hi hj
  simpa using Fintype.card_le_of_injective f hfinj

/-- Sanity check ($d = 0$): every $0$-regular graph on $n$ vertices is partitioned into $n$
single-vertex paths. -/
@[category test, AMS 5]
theorem magnant_martin_zero_regular {V : Type*} [Fintype V]
    (G : SimpleGraph V) [DecidableRel G.Adj] (_hreg : G.IsRegularOfDegree 0) :
    ∃ k : ℕ, k * (0 + 1) ≤ Fintype.card V ∧ HasPathPartition G k := by
  refine ⟨Fintype.card V, by omega, ?_⟩
  let e : Fin (Fintype.card V) ≃ V := (Fintype.equivFin V).symm
  refine ⟨fun i => [e i], ?_, ?_, ?_⟩
  · intro i
    exact ⟨List.cons_ne_nil _ _, List.nodup_singleton _, List.isChain_singleton _⟩
  · intro i j hij v hvi hvj
    simp only [List.mem_singleton] at hvi hvj
    exact hij (e.injective (hvi.symm.trans hvj))
  · intro v
    exact ⟨e.symm v, by simp⟩

/-- Sanity check (complete graph $K_{d+1}$): the complete graph on $d + 1$ vertices is $d$-regular
and is covered by a single Hamiltonian path. -/
@[category test, AMS 5]
theorem magnant_martin_complete (d : ℕ) :
    (⊤ : SimpleGraph (Fin (d + 1))).IsRegularOfDegree d ∧
      HasPathPartition (⊤ : SimpleGraph (Fin (d + 1))) 1 := by
  constructor
  · intro v
    have hnb : (⊤ : SimpleGraph (Fin (d + 1))).neighborFinset v = Finset.univ.erase v := by
      ext w
      simp [ne_comm]
    rw [SimpleGraph.degree, hnb, Finset.card_erase_of_mem (Finset.mem_univ v), Finset.card_univ,
      Fintype.card_fin]
    omega
  · refine ⟨fun _ => List.finRange (d + 1), ?_, ?_, ?_⟩
    · intro _
      refine ⟨?_, List.nodup_finRange (d + 1), ?_⟩
      · intro h
        have hlen := congrArg List.length h
        simp at hlen
      · rw [List.isChain_iff_getElem]
        intro i hi
        simp only [top_adj, List.getElem_finRange]
        intro h
        have := congrArg Fin.val h
        simp at this
    · intro i j hij
      exact absurd (Subsingleton.elim i j) hij
    · intro v
      exact ⟨0, List.mem_finRange v⟩

/-- Sanity check ($d = 1$): every $1$-regular finite simple graph on $n$ vertices is partitioned
into $n / 2$ vertex-disjoint edges (paths of length $1$), with $k \cdot 2 = n$. -/
@[category test, AMS 5]
theorem magnant_martin_one_regular {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj] (hreg : G.IsRegularOfDegree 1) :
    ∃ k : ℕ, k * (1 + 1) ≤ Fintype.card V ∧ HasPathPartition G k := by
  have huniq : ∀ v : V, ∃! w : V, G.Adj v w := by
    intro v
    have hcard : (G.neighborFinset v).card = 1 := hreg v
    obtain ⟨w, hw⟩ := Finset.card_eq_one.mp hcard
    refine ⟨w, ?_, ?_⟩
    · have : w ∈ G.neighborFinset v := hw ▸ Finset.mem_singleton_self w
      exact (G.mem_neighborFinset v w).mp this
    · intro u hu
      have : u ∈ G.neighborFinset v := (G.mem_neighborFinset v u).mpr hu
      rw [hw, Finset.mem_singleton] at this
      exact this
  choose f hf_adj hf_uniq using huniq
  have hf_ne : ∀ v, v ≠ f v := fun v => G.ne_of_adj (hf_adj v)
  have hf_inv : ∀ v, f (f v) = v := fun v => (hf_uniq (f v) v (hf_adj v).symm).symm
  let e : V ≃ Fin (Fintype.card V) := Fintype.equivFin V
  let S : Finset V := Finset.univ.filter fun v => e v < e (f v)
  have hS_disj : Disjoint S (S.image f) := by
    rw [Finset.disjoint_left]
    intro v hvS hvImg
    rw [Finset.mem_image] at hvImg
    rcases hvImg with ⟨u, huS, rfl⟩
    simp only [S, Finset.mem_filter, Finset.mem_univ, true_and] at hvS huS
    rw [hf_inv] at hvS
    exact lt_asymm huS hvS
  have hS_union : S ∪ S.image f = Finset.univ := by
    ext v
    simp only [Finset.mem_union, Finset.mem_image, Finset.mem_univ, iff_true]
    rcases lt_trichotomy (e v) (e (f v)) with hlt | heq | hgt
    · left
      simp [S, hlt]
    · exact absurd (e.injective heq) (hf_ne v)
    · right
      refine ⟨f v, ?_, hf_inv v⟩
      simp [S, hf_inv, hgt]
  have hcard_eq : 2 * S.card = Fintype.card V := by
    have hcard_img : (S.image f).card = S.card :=
      Finset.card_image_of_injective S (Function.Involutive.injective hf_inv)
    have h1 := Finset.card_union_of_disjoint hS_disj
    rw [hS_union, Finset.card_univ, hcard_img] at h1
    omega
  refine ⟨S.card, by omega, ?_⟩
  let eS : Fin S.card ≃ S := (Fintype.equivFinOfCardEq (Fintype.card_coe S)).symm
  refine ⟨fun i => [(eS i).1, f (eS i).1], ?_, ?_, ?_⟩
  · intro i
    refine ⟨List.cons_ne_nil _ _, ?_, ?_⟩
    · simp [hf_ne]
    · exact List.IsChain.cons_cons (hf_adj _) (List.isChain_singleton _)
  · intro i j hij v hvi hvj
    have hiS : (eS i).1 ∈ S := (eS i).2
    have hjS : (eS j).1 ∈ S := (eS j).2
    simp only [S, Finset.mem_filter, Finset.mem_univ, true_and] at hiS hjS
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hvi hvj
    have heq_val : (eS i).1 = (eS j).1 := by
      rcases hvi with rfl | rfl <;> rcases hvj with h | h
      · exact h
      · rw [h] at hiS
        rw [hf_inv] at hiS
        exact absurd hiS (lt_asymm hjS)
      · rw [← h] at hjS
        rw [hf_inv] at hjS
        exact absurd hjS (lt_asymm hiS)
      · exact Function.Involutive.injective hf_inv h
    exact hij (eS.injective (Subtype.ext heq_val))
  · intro v
    by_cases hv : v ∈ S
    · refine ⟨eS.symm ⟨v, hv⟩, ?_⟩
      simp
    · have hfv : f v ∈ S := by
        have hmem : v ∈ S ∪ S.image f := by rw [hS_union]; exact Finset.mem_univ v
        rcases Finset.mem_union.mp hmem with h1 | h2
        · exact absurd h1 hv
        · rcases Finset.mem_image.mp h2 with ⟨u, huS, rfl⟩
          rwa [hf_inv]
      refine ⟨eS.symm ⟨f v, hfv⟩, ?_⟩
      simp [hf_inv]

/-- The disjoint union of `m` copies of the complete graph $K_{d+1}$. -/
def completeUnion (m d : ℕ) : SimpleGraph (Fin m × Fin (d + 1)) where
  Adj x y := x.1 = y.1 ∧ x.2 ≠ y.2
  symm := ⟨fun _ _ ⟨h1, h2⟩ => ⟨h1.symm, h2.symm⟩⟩
  loopless := ⟨fun _ ⟨_, h⟩ => h rfl⟩

instance (m d : ℕ) : DecidableRel (completeUnion m d).Adj :=
  fun x y => inferInstanceAs (Decidable (x.1 = y.1 ∧ x.2 ≠ y.2))

/-- Every chain in `completeUnion m d` stays within a single copy of $K_{d+1}$. -/
@[category API, AMS 5]
lemma completeUnion_isChain_fst_eq {m d : ℕ} :
    ∀ {L : List (Fin m × Fin (d + 1))}, L.IsChain (completeUnion m d).Adj →
      ∀ x ∈ L, ∀ y ∈ L, x.1 = y.1
  | [], _, _, hx, _, _ => nomatch hx
  | [_], _, _, hx, _, hy => by
    simp only [List.mem_singleton] at hx hy
    rw [hx, hy]
  | a :: b :: t, hchain, x, hx, y, hy => by
    rw [List.isChain_cons_cons] at hchain
    have ih := completeUnion_isChain_fst_eq hchain.2
    have hab : a.1 = b.1 := hchain.1.1
    rcases List.mem_cons.mp hx with rfl | hx' <;> rcases List.mem_cons.mp hy with rfl | hy'
    · rfl
    · exact hab.trans (ih b List.mem_cons_self y hy')
    · exact (ih x hx' b List.mem_cons_self).trans hab.symm
    · exact ih x hx' y hy'

/-- Sanity check (sharpness): the disjoint union of $m$ copies of $K_{d+1}$ is $d$-regular on
$m(d+1)$ vertices, and any vertex-disjoint path partition requires at least $m$ paths. -/
@[category test, AMS 5]
theorem magnant_martin_sharp_complete_union (m d : ℕ) :
    (completeUnion m d).IsRegularOfDegree d ∧
      ∀ k, HasPathPartition (completeUnion m d) k → m ≤ k := by
  constructor
  · intro ⟨a, b⟩
    have hnb : (completeUnion m d).neighborFinset (a, b) =
        (Finset.univ.erase b).map ⟨fun y => (a, y), fun _ _ h => (Prod.mk.inj h).2⟩ := by
      ext ⟨a', b'⟩
      rw [SimpleGraph.mem_neighborFinset]
      simp only [completeUnion, Finset.mem_map, Finset.mem_erase, Finset.mem_univ, and_true]
      constructor
      · rintro ⟨rfl, hne⟩
        exact ⟨b', hne.symm, rfl⟩
      · rintro ⟨y, hne, h⟩
        rcases Prod.mk.inj h with ⟨rfl, rfl⟩
        exact ⟨rfl, hne.symm⟩
    rw [SimpleGraph.degree, hnb, Finset.card_map, Finset.card_erase_of_mem (Finset.mem_univ b),
      Finset.card_univ, Fintype.card_fin]
    omega
  · intro k ⟨P, hpath, _, hcov⟩
    have hchoose : ∀ a : Fin m, ∃ i : Fin k, (a, (0 : Fin (d + 1))) ∈ P i :=
      fun a => hcov (a, 0)
    choose g hg using hchoose
    have hginj : Function.Injective g := by
      intro a b hab
      exact completeUnion_isChain_fst_eq (hpath (g a)).2.2 (a, 0) (hg a) (b, 0) (hab ▸ hg b)
    simpa using Fintype.card_le_of_injective g hginj

end MagnantMartinConjecture
