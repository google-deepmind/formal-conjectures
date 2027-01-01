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
# The missing Moore graph

A Moore graph of diameter $2$ is a $d$-regular graph with diameter $2$ and girth $5$. Such a graph
has exactly $d^2 + 1$ vertices. Hoffman and Singleton proved that $d \in \{2, 3, 7, 57\}$ [HS60].
The $5$-cycle, the Petersen graph and the Hoffman–Singleton graph are the Moore graphs of degree
$2$, $3$ and $7$. It is unknown whether a Moore graph of degree $57$ exists. It would have
$3250$ vertices.

*References:*
- [Wikipedia](https://en.wikipedia.org/wiki/Moore_graph)
- [HS60] Hoffman, A. J. and Singleton, R. R., *On Moore graphs with diameters 2 and 3*.
  IBM J. Res. Develop. 4 (1960), 497-504.
- [Da19] Dalfó, C., *A survey on the missing Moore graph*. Linear Algebra Appl. 569 (2019), 1-14.
-/

@[expose] public section

open SimpleGraph

namespace MooreGraph

/--
Does there exist a Moore graph of degree $57$, that is, a $57$-regular graph with diameter $2$
and girth $5$? Such a graph has $57^2 + 1 = 3250$ vertices.
-/
@[category research open, question, AMS 5]
theorem moore_graph_degree_57 :
    ∃ (G : SimpleGraph (Fin 3250)) (_ : DecidableRel G.Adj),
      G.IsRegularOfDegree 57 ∧ G.diam = 2 ∧ G.girth = 5 := by
  sorry

/--
Hoffman–Singleton theorem: if a $d$-regular graph has diameter $2$ and girth $5$, then
$d \in \{2, 3, 7, 57\}$ [HS60].
-/
@[category research solved, AMS 5,
  formal_proof using lean4 at
    "https://palomar-registry.org/entry.html?id=PALOMAR-2026-10-17-000018"]
theorem moore_graph_degree_57.variants.hoffman_singleton {V : Type*} [Fintype V]
    (G : SimpleGraph V) [DecidableRel G.Adj] (d : ℕ) (hd : G.IsRegularOfDegree d)
    (hdiam : G.diam = 2) (hgirth : G.girth = 5) : d ∈ ({2, 3, 7, 57} : Finset ℕ) := by
  sorry

/--
A $d$-regular graph with diameter $2$ and girth $5$ has exactly $d^2 + 1$ vertices [HS60].
-/
@[category research solved, AMS 5]
theorem moore_graph_degree_57.variants.card {V : Type*} [Fintype V]
    (G : SimpleGraph V) [DecidableRel G.Adj] (d : ℕ) (hd : G.IsRegularOfDegree d)
    (hdiam : G.diam = 2) (hgirth : G.girth = 5) : Fintype.card V = d ^ 2 + 1 := by
  have hne : G.diam ≠ 0 := by omega
  have := nontrivial_of_diam_ne_zero hne
  have he : G.ediam = 2 := by
    rw [← natCast_diam_eq_ediam_iff.mpr (ediam_ne_top_of_diam_ne_zero hne), hdiam]
    norm_num
  have hs : G.IsSRGWith (Fintype.card V) d 0 1 := by
    refine ⟨rfl, hd, ?_, ?_⟩
    · intro u v huv
      refine Fintype.card_eq_zero_iff.mpr ⟨fun ⟨w, hw⟩ ↦ ?_⟩
      obtain ⟨huw, hvw⟩ := G.mem_commonNeighbors.mp hw
      have hc : (Walk.cons huv (.cons hvw (.cons huw.symm .nil))).IsCycle := by
        rw [Walk.isCycle_iff_isPath_tail_and_le_length]
        simp [hvw.ne, huv.ne.symm, huw.ne.symm]
      have := hc.girth_le_length
      simp [hgirth] at this
    · intro u v huv hna
      have hn : (G.commonNeighbors u v).Nonempty := by
        by_contra! hempty
        exact (two_lt_edist_iff.mpr ⟨huv, hna, hempty⟩).not_ge
          (edist_le_ediam.trans_eq he)
      obtain ⟨w, hw⟩ := hn
      refine Fintype.card_eq_one_iff.mpr ⟨⟨w, hw⟩, ?_⟩
      rintro ⟨x, hx⟩
      apply Subtype.ext
      change x = w
      by_contra hxw
      obtain ⟨huw, hvw⟩ := G.mem_commonNeighbors.mp hw
      obtain ⟨hux, hvx⟩ := G.mem_commonNeighbors.mp hx
      have hc : (Walk.cons hux (.cons hvx.symm (.cons hvw (.cons huw.symm .nil)))).IsCycle := by
        rw [Walk.isCycle_iff_isPath_tail_and_le_length]
        simp [hvx.ne.symm, hxw, hux.ne.symm, hvw.ne, huv.symm, huw.ne.symm]
      have := hc.girth_le_length
      simp [hgirth] at this
  have hp := hs.param_eq G Fintype.card_pos
  obtain ⟨v⟩ := ‹Nontrivial V›.to_nonempty
  have hlt := G.degree_lt_card_verts v
  rw [hd v] at hlt
  rw [Nat.sub_zero, Nat.mul_sub, mul_one, mul_one] at hp
  have : d ≤ d * d := by nlinarith
  rw [sq]
  omega

end MooreGraph
