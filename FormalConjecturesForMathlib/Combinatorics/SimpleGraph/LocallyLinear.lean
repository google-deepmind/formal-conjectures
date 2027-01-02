/-
Copyright 2027 The Formal Conjectures Authors.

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

public import Mathlib.Combinatorics.SimpleGraph.Triangle.Basic
import Mathlib.Combinatorics.SimpleGraph.AdjMatrix

/-!
# Common neighbors in locally linear graphs

A graph is locally linear if every edge lies in exactly one triangle.
If each nonadjacent pair also has exactly two common neighbors, the graph is regular.
-/

@[expose] public section

namespace SimpleGraph

variable {V : Type*} {G : SimpleGraph V}

private lemma exists_third_vertex [DecidableEq V] {s : Finset V} {x y : V}
    (hs : G.IsNClique 3 s) (hx : x ∈ s) (hy : y ∈ s) (hne : x ≠ y) :
    ∃ z ∈ G.commonNeighbors x y, s = {x, y, z} := by
  obtain ⟨z, hz, hz'⟩ := Finset.exists_mem_notMem_of_card_lt_card
    (show ({x, y} : Finset V).card < s.card by rw [Finset.card_pair hne, hs.card_eq]; decide)
  simp only [Finset.mem_insert, Finset.mem_singleton, not_or, ← Ne.eq_def] at hz'
  refine ⟨z, (G.mem_commonNeighbors).mpr
    ⟨hs.isClique hx hz hz'.1.symm, hs.isClique hy hz hz'.2.symm⟩, ?_⟩
  symm
  apply Finset.eq_of_subset_of_card_le
  · simp [Finset.insert_subset_iff, hx, hy, hz]
  · rw [hs.card_eq, Finset.card_triple_eq_three_iff.mpr ⟨hne, hz'.1.symm, hz'.2.symm⟩]

/-- Each edge lies in exactly one triangle iff its endpoints have one common neighbor. -/
lemma locallyLinear_iff_ncard_commonNeighbors :
    G.LocallyLinear ↔ ∀ x y, G.Adj x y → (G.commonNeighbors x y).ncard = 1 := by
  classical
  constructor
  · intro h x y hxy
    obtain ⟨s, hs, hx, hy⟩ := h.2 hxy
    obtain ⟨z, hz, rfl⟩ := exists_third_vertex hs hx hy hxy.ne
    refine Set.ncard_eq_one.mpr ⟨z, Set.Subset.antisymm ?_ (Set.singleton_subset_iff.mpr hz)⟩
    intro w hw
    have hw' := (G.mem_commonNeighbors).mp hw
    have ht : G.IsNClique 3 {x, y, w} := is3Clique_triple_iff.mpr ⟨hxy, hw'⟩
    have he : ({x, y, w} : Finset V) = {x, y, z} := by
      by_contra hn
      apply hxy.ne
      apply h.1 (mem_cliqueSet_iff.mpr ht) (mem_cliqueSet_iff.mpr hs) hn <;> simp
    have hwz : w ∈ ({x, y, z} : Finset V) := by rw [← he]; simp
    simpa [hw'.1.ne.symm, hw'.2.ne.symm] using hwz
  · intro h
    constructor
    · intro s hs t ht hst x hx y hy
      by_contra hne
      have hs' := mem_cliqueSet_iff.mp hs
      have hxy := hs'.isClique hx.1 hy.1 hne
      obtain ⟨z, hz, rfl⟩ := exists_third_vertex hs' hx.1 hy.1 hne
      obtain ⟨w, hw, rfl⟩ := exists_third_vertex (mem_cliqueSet_iff.mp ht) hx.2 hy.2 hne
      obtain ⟨a, ha⟩ := Set.ncard_eq_one.mp (h x y hxy)
      rw [ha, Set.mem_singleton_iff] at hz hw
      exact hst (by rw [hz, hw])
    · intro x y hxy
      obtain ⟨z, hz⟩ := Set.ncard_eq_one.mp (h x y hxy)
      have hm : z ∈ G.commonNeighbors x y := by rw [hz]; simp
      exact ⟨{x, y, z}, is3Clique_triple_iff.mpr ⟨hxy, (G.mem_commonNeighbors).mp hm⟩,
        by simp, by simp⟩

variable [Fintype V] [DecidableEq V] [DecidableRel G.Adj]

/-- In a locally linear graph with two common neighbors per nonedge, all degrees agree. -/
lemma LocallyLinear.degree_eq_of_two_commonNeighbors (h : G.LocallyLinear)
    (hn : Pairwise fun i j ↦ ¬ G.Adj i j → Fintype.card (G.commonNeighbors i j) = 2)
    (x y : V) : G.degree x = G.degree y := by
  let A := G.adjMatrix ℕ
  let B : Matrix V V ℕ := Matrix.of fun i j ↦ (if i = j then G.degree i else 0) + 2
  -- Off the diagonal, the entries of A² count common neighbors.
  have hB : A ^ 2 + A + 2 • (1 : Matrix V V ℕ) = B := by
    ext i j
    by_cases hij : i = j
    · subst j
      simp only [B, A, pow_two, Matrix.add_apply, adjMatrix_mul_self_apply_self,
        Matrix.smul_apply, Matrix.one_apply_eq, Matrix.of_apply, adjMatrix_apply]
      simp
    simp only [A, B, Matrix.add_apply, adjMatrix_pow_apply_eq_card_walk, Matrix.smul_apply,
      Matrix.one_apply_ne hij, smul_zero, add_zero, Matrix.of_apply, ite_eq_right hij, zero_add]
    rw [@Fintype.card_congr _ _ (G.fintypeSetWalkLength i j 2) _
      (G.walkLengthTwoEquivCommonNeighbors i j)]
    by_cases ha : G.Adj i j
    · simp only [adjMatrix_apply, ha, ite_true, Set.fintypeCard_eq_ncard,
        locallyLinear_iff_ncard_commonNeighbors.mp h i j ha]
      decide
    · simp [adjMatrix_apply, ha, hn hij ha]
  -- Since B is a polynomial in A, it commutes with A. Comparing the (x, y) entries
  -- gives 2 d(x) + A(x,y) d(y) = 2 d(y) + A(x,y) d(x).
  have hc : A * B = B * A := by
    rw [← hB]
    simp only [mul_add, add_mul, pow_two, mul_assoc, mul_smul_comm, smul_mul_assoc,
      mul_one, one_mul]
  have e := congrArg (fun M ↦ M x y) hc
  by_cases hxy : G.Adj x y <;>
    simp [A, B, adjMatrix_mul_apply, mul_adjMatrix_apply, Finset.sum_add_distrib,
      G.adj_comm y x, hxy] at e <;> omega

end SimpleGraph
