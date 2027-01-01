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
# Erdős Problem 167

*References:*
- [erdosproblems.com/167](https://www.erdosproblems.com/167)
- [Er88] Erdős, P., *Problems and results in combinatorial analysis and graph theory*.
  Discrete Math. (1988), 81-92.
- [Ha99] Haxell, P. E., *Packing and covering triangles in graphs*. Discrete Math. (1999),
  251-254.
- [KaPa22] Kahn, J. and Park, J., *Tuza's conjecture for random graphs*. Random Structures
  Algorithms (2022).
-/

@[expose] public section

namespace Erdos167

open SimpleGraph

variable {V : Type*} [DecidableEq V]

/--
If $G$ is a graph with at most $k$ edge disjoint triangles then can $G$ be made triangle-free
after removing at most $2k$ edges?

A problem of Tuza.
-/
@[category research open, AMS 5, question]
theorem erdos_167 : ∀ (V : Type) [Fintype V] [DecidableEq V] (G : SimpleGraph V) (k : ℕ),
      (∀ T, IsTrianglePacking G T → T.card ≤ k) → CanBeMadeTriangleFree G (2 * k) := by
  sorry

/--
It is trivial that $G$ can be made triangle-free after removing at most $3k$ edges: delete all
edges of a maximal family of edge-disjoint triangles.
-/
@[category textbook, AMS 5]
theorem erdos_167.variants.three_mul [Fintype V] (G : SimpleGraph V) (k : ℕ)
    (hk : ∀ T, IsTrianglePacking G T → T.card ≤ k) : CanBeMadeTriangleFree G (3 * k) := by
  classical
  -- Take a triangle packing `T` of maximum size and delete the edges of its triangles.
  obtain ⟨T, hT, hmax⟩ := (Finset.univ.filter (IsTrianglePacking G)).exists_max_image Finset.card
    ⟨∅, by simp [IsTrianglePacking]⟩
  replace hT := (Finset.mem_filter.1 hT).2
  refine ⟨T.biUnion fun t ↦ t.offDiag.image Sym2.mk.uncurry, fun e he ↦ ?_, ?_, fun s hs ↦ ?_⟩
  · obtain ⟨t, ht, he⟩ := Finset.mem_biUnion.1 (Finset.mem_coe.1 he)
    obtain ⟨⟨a, b⟩, hab, rfl⟩ := Finset.mem_image.1 he
    obtain ⟨ha, hb, hne⟩ := Finset.mem_offDiag.1 hab
    exact (hT.1 t ht).isClique ha hb hne
  · calc (T.biUnion fun t ↦ t.offDiag.image Sym2.mk.uncurry).card
        ≤ ∑ t ∈ T, (t.offDiag.image Sym2.mk.uncurry).card := Finset.card_biUnion_le
      _ = ∑ _t ∈ T, 3 := Finset.sum_congr rfl fun t ht ↦ by
        rw [Sym2.card_image_offDiag, (hT.1 t ht).card_eq]; rfl
      _ = 3 * T.card := by rw [Finset.sum_const, smul_eq_mul, mul_comm]
      _ ≤ 3 * k := Nat.mul_le_mul_left 3 (hk T hT)
  · -- A triangle `s` that survives shares at most one vertex with each triangle of `T`,
    -- so `insert s T` is a larger packing.
    have hsG : G.IsNClique 3 s := hs.mono (G.deleteEdges_le _)
    have hst : ∀ t ∈ T, (s ∩ t).card ≤ 1 := by
      intro t ht
      by_contra hlt
      obtain ⟨a, ha, b, hb, hab⟩ := Finset.one_lt_card.1 (not_le.1 hlt)
      rw [Finset.mem_inter] at ha hb
      have hadj := hs.isClique ha.1 hb.1 hab
      rw [deleteEdges_adj] at hadj
      exact hadj.2 (Finset.mem_coe.2 (Finset.mem_biUnion.2
        ⟨t, ht, Finset.mem_image.2 ⟨(a, b), Finset.mem_offDiag.2 ⟨ha.2, hb.2, hab⟩, rfl⟩⟩))
    have hsT : s ∉ T := fun h ↦ by
      have := hst s h
      rw [Finset.inter_self, hsG.card_eq] at this
      omega
    have hpack : IsTrianglePacking G (insert s T) := by
      refine ⟨fun t ht ↦ ?_, ?_⟩
      · rcases Finset.mem_insert.1 ht with rfl | ht
        exacts [hsG, hT.1 t ht]
      · rw [Finset.coe_insert, Set.pairwise_insert]
        exact ⟨hT.2, fun t ht _ ↦ ⟨hst t ht, by rw [Finset.inter_comm]; exact hst t ht⟩⟩
    have := hmax _ (Finset.mem_filter.2 ⟨Finset.mem_univ _, hpack⟩)
    rw [Finset.card_insert_of_notMem hsT] at this
    omega

/--
The example of $K_4$ shows that $2k$ would be best possible: $K_4$ has at most one edge
disjoint triangle, but cannot be made triangle-free by removing one edge.
-/
@[category textbook, AMS 5]
theorem erdos_167.variants.K4 :
    (∀ T, IsTrianglePacking (⊤ : SimpleGraph (Fin 4)) T → T.card ≤ 1) ∧
      ¬ CanBeMadeTriangleFree (⊤ : SimpleGraph (Fin 4)) 1 := by
  refine ⟨fun T hT ↦ Finset.card_le_one.2 fun s hs t ht ↦ ?_, ?_⟩
  · -- Two different triangles on four vertices share two vertices.
    by_contra hne
    have h := hT.2 (Finset.mem_coe.2 hs) (Finset.mem_coe.2 ht) hne
    have h4 : (s ∪ t).card ≤ 4 := by simpa using Finset.card_le_univ (s ∪ t)
    have := Finset.card_inter_add_card_union s t
    rw [(hT.1 s hs).card_eq, (hT.1 t ht).card_eq] at this
    omega
  · -- After deleting one edge `ab`, the three vertices other than `a` still form a triangle.
    rintro ⟨S, -, hS, hfree⟩
    obtain ⟨e, he⟩ := Finset.card_le_one_iff_subset_singleton.1 hS
    induction e using Sym2.ind with
    | _ a b =>
      refine hfree (Finset.univ.erase a) ⟨fun x hx y hy hxy ↦ ?_, by simp⟩
      rw [deleteEdges_adj]
      refine ⟨hxy, fun hmem ↦ ?_⟩
      have := Finset.mem_singleton.1 (he (Finset.mem_coe.1 hmem))
      rw [Sym2.eq_iff] at this
      rcases this with ⟨rfl, -⟩ | ⟨-, rfl⟩
      · exact (Finset.mem_erase.1 hx).1 rfl
      · exact (Finset.mem_erase.1 hy).1 rfl

end Erdos167
