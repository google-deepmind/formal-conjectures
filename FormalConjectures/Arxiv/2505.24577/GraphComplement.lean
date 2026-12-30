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
# The graph complement conjecture for minimum rank

The graph complement conjecture grew out of the 2006 AIM workshop on spectra of matrices
described by graphs. Barioli, Barrett, Fallat, Hall, Hogben and van der Holst established the
ordinary conjecture for graphs on at most ten vertices in [*On the graph complement conjecture
for minimum rank*, §4](https://doi.org/10.1016/j.laa.2010.12.024).

Barioli, Fallat, Gupta and Li state the ordinary and positive semidefinite versions as
[Conjectures 1.1 and 1.2](https://arxiv.org/html/2505.24577v1#S1).
-/

@[expose] public section

namespace Arxiv.«2505.24577»

variable {V : Type*}

/-- Real symmetric matrices whose nonzero off-diagonal entries are precisely the edges of $G$.
The diagonal entries are unrestricted. -/
def realizations (G : SimpleGraph V) : Set (Matrix V V ℝ) :=
  {A | A.IsSymm ∧ ∀ i j, i ≠ j → (A i j ≠ 0 ↔ G.Adj i j)}

variable [Fintype V]

/-- The least rank of a real symmetric realization of $G$. -/
noncomputable def minRank (G : SimpleGraph V) : ℕ :=
  sInf (Matrix.rank '' realizations G)

/-- The least rank of a positive semidefinite realization of $G$. -/
noncomputable def minPSDRank (G : SimpleGraph V) : ℕ :=
  sInf (Matrix.rank '' {A ∈ realizations G | A.PosSemidef})

/-- Conjecture 1.1. The minimum ranks of a graph and its complement sum to at most $|V|+2$. -/
@[category research open, AMS 5 15]
theorem graph_complement (G : SimpleGraph V) :
    minRank G + minRank Gᶜ ≤ Fintype.card V + 2 := by
  sorry

/-- Conjecture 1.2 proposes the same bound for positive semidefinite minimum rank. -/
@[category research open, AMS 5 15]
theorem graph_complement.variants.positive_semidefinite (G : SimpleGraph V) :
    minPSDRank G + minPSDRank Gᶜ ≤ Fintype.card V + 2 := by
  sorry

/-- The graph Laplacian has the required off-diagonal pattern. -/
@[category API, AMS 5 15]
theorem lapMatrix_mem_realizations (G : SimpleGraph V) [DecidableEq V] [DecidableRel G.Adj] :
    G.lapMatrix ℝ ∈ realizations G := by
  refine ⟨G.isSymm_lapMatrix ℝ, fun i j hij ↦ ?_⟩
  by_cases h : G.Adj i j <;>
    simp [SimpleGraph.lapMatrix, SimpleGraph.degMatrix, Matrix.diagonal_apply_ne _ hij,
      SimpleGraph.adjMatrix_apply, h]

/-- Both minimum ranks are attained. The Laplacian is a positive semidefinite witness that
both sets of ranks are nonempty. -/
@[category API, AMS 5 15]
theorem minRanks_mem (G : SimpleGraph V) :
    minRank G ∈ Matrix.rank '' realizations G ∧
    minPSDRank G ∈ Matrix.rank '' {A ∈ realizations G | A.PosSemidef} := by
  classical
  have hL := lapMatrix_mem_realizations G
  exact ⟨Nat.sInf_mem ⟨_, _, hL, rfl⟩,
    Nat.sInf_mem ⟨_, _, ⟨hL, G.posSemidef_lapMatrix ℝ⟩, rfl⟩⟩

@[category API, AMS 5 15]
theorem minRank_le_minPSDRank (G : SimpleGraph V) : minRank G ≤ minPSDRank G := by
  obtain ⟨A, ⟨hA, _⟩, hr⟩ := (minRanks_mem G).2
  exact Nat.sInf_le ⟨A, hA, hr⟩

/-- The positive semidefinite graph complement bound implies the ordinary bound. -/
@[category API, AMS 5 15]
theorem graph_complement_of_psd (G : SimpleGraph V)
    (h : minPSDRank G + minPSDRank Gᶜ ≤ Fintype.card V + 2) :
    minRank G + minRank Gᶜ ≤ Fintype.card V + 2 :=
  (add_le_add (minRank_le_minPSDRank G) (minRank_le_minPSDRank Gᶜ)).trans h

/-- Each connected component contributes a dimension to the kernel of the Laplacian. -/
@[category API, AMS 5 15]
theorem minPSDRank_add_components_le (G : SimpleGraph V) :
    minPSDRank G + Nat.card G.ConnectedComponent ≤ Fintype.card V := by
  classical
  have h : minPSDRank G ≤ (G.lapMatrix ℝ).rank :=
    Nat.sInf_le ⟨_, ⟨lapMatrix_mem_realizations G, G.posSemidef_lapMatrix ℝ⟩, rfl⟩
  have hr : (G.lapMatrix ℝ).rank + Nat.card G.ConnectedComponent = Fintype.card V := by
    rw [Matrix.rank, ← Matrix.toLin'_apply', Nat.card_eq_fintype_card,
      G.card_connectedComponent_eq_finrank_ker_toLin'_lapMatrix,
      LinearMap.finrank_range_add_finrank_ker, Module.finrank_pi]
  omega

/-- A nonempty graph has at least one component, giving an upper bound of $|V|-1$. -/
@[category API, AMS 5 15]
theorem minPSDRank_le_card_sub_one (G : SimpleGraph V) :
    minPSDRank G ≤ Fintype.card V - 1 := by
  have := minPSDRank_add_components_le G
  cases isEmpty_or_nonempty V
  · have := Fintype.card_eq_zero (α := V)
    omega
  · have := Nat.card_pos (α := G.ConnectedComponent)
    omega

/-- An induced path with $k$ edges forces every realization to have rank at least $k$.
Deleting the first row and last column of the path submatrix gives a triangular minor. -/
@[category API, AMS 5 15]
theorem path_length_le_minRank {k : ℕ} {G : SimpleGraph V}
    (e : SimpleGraph.pathGraph (k + 1) ↪g G) : k ≤ minRank G := by
  obtain ⟨A, hA, hr⟩ := (minRanks_mem G).1
  have hadj (i j : Fin (k + 1)) (hij : i ≠ j) :
      A (e i) (e j) ≠ 0 ↔ i.val + 1 = j.val ∨ j.val + 1 = i.val :=
    ((hA.2 _ _ (e.injective.ne hij)).trans e.map_rel_iff).trans SimpleGraph.pathGraph_adj
  let B := A.submatrix (fun i : Fin k ↦ e i.succ) (fun j : Fin k ↦ e j.castSucc)
  have hB : B.IsUpperTriangular := by
    intro i j hji
    change j < i at hji
    by_contra hn
    have := (hadj _ _ (Fin.castSucc_lt_succ_iff.mpr hji.le).ne').mp hn
    change j.val < i.val at hji
    change i.val + 1 + 1 = j.val ∨ j.val + 1 = i.val + 1 at this
    omega
  have hdet : B.det ≠ 0 := by
    rw [Matrix.det_of_isUpperTriangular hB]
    exact Finset.prod_ne_zero_iff.mpr fun i _ ↦ (hadj _ _ i.castSucc_lt_succ.ne').mpr (Or.inr rfl)
  calc
    k = B.rank := by simpa using (Matrix.rank_of_det_ne_zero hdet).symm
    _ ≤ A.rank := Matrix.rank_submatrix_le _ _ _
    _ = minRank G := hr

/-- The ordinary conjecture holds when either graph has minimum rank at most three. -/
@[category research solved, AMS 5 15]
theorem graph_complement.variants.rank_le_three (G : SimpleGraph V)
    (h : minRank G ≤ 3 ∨ minRank Gᶜ ≤ 3) : minRank G + minRank Gᶜ ≤ Fintype.card V + 2 := by
  have := (minRank_le_minPSDRank G).trans (minPSDRank_le_card_sub_one G)
  have := (minRank_le_minPSDRank Gᶜ).trans (minPSDRank_le_card_sub_one Gᶜ)
  omega

/-- The positive semidefinite conjecture holds on graphs of order at most four. -/
@[category research solved, AMS 5 15]
theorem graph_complement.variants.psd_order_le_four (G : SimpleGraph V) (hn : Fintype.card V ≤ 4) :
    minPSDRank G + minPSDRank Gᶜ ≤ Fintype.card V + 2 := by
  have := minPSDRank_le_card_sub_one G
  have := minPSDRank_le_card_sub_one Gᶜ
  omega

/-- The four-vertex path attains the conjectured bound of six. Its complement is also a path. -/
@[category research solved, AMS 5 15]
theorem graph_complement.variants.sharp_path_four :
    minRank (SimpleGraph.pathGraph 4) + minRank (SimpleGraph.pathGraph 4)ᶜ = 6 := by
  let e : SimpleGraph.pathGraph 4 ↪g (SimpleGraph.pathGraph 4)ᶜ :=
    { toFun := ![2, 0, 3, 1]
      inj' := by decide
      map_rel_iff' := by
        intro i j
        simp only [SimpleGraph.compl_adj, SimpleGraph.pathGraph_adj]
        fin_cases i <;> fin_cases j <;> decide }
  have hp := path_length_le_minRank (k := 3) (G := SimpleGraph.pathGraph 4) .refl
  have hc := path_length_le_minRank (k := 3) e
  have hu := graph_complement_of_psd _ (graph_complement.variants.psd_order_le_four
    (SimpleGraph.pathGraph 4) (by simp))
  simp only [Fintype.card_fin] at hu
  omega

end Arxiv.«2505.24577»
