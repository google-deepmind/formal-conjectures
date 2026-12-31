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
# Erdős Problem 64

*References:*
- [erdosproblems.com/64](https://www.erdosproblems.com/64)
- [Ca25] Carr, A., *Cycles of Length 4 or 8 in Graphs with Diameter 2 and Minimum Degree at Least
  3*, [arXiv:2508.19302](https://arxiv.org/abs/2508.19302) (2025).
- [Te26] Temeller, M. C., *Partial result on Erdős #64: graphs of diameter ≤ 3 and minimum degree
  ≥ 4 contain a 4-cycle or an 8-cycle* (2026),
  [GitHub](https://github.com/zey9310/zey9310-math/issues/1); proof claim 383 on
  [erdosproblems.com/forum/thread/64/proof-claims](https://www.erdosproblems.com/forum/thread/64/proof-claims).
- [Ma04] K. Markström, *Extremal graphs for some problems on cycles in graphs*, Congr. Numer. 171 (2004), 179–192.
- [Ga26] D. Garcia, *Small graphs without power-of-two cycles: a lower bound of 24, a correction to a construction of Exoo, and explicit bounds for $f(k)$*, arXiv:2609.04686 (2026).
- [He26] K. Henry, *Improved cubic graph constructions avoiding power-of-two cycle lengths*, Zenodo preprint (2026), doi:10.5281/zenodo.23886386.
-/

@[expose] public section

namespace Erdos64

/--
Does every finite graph with minimum degree at least $3$
contain a cycle of length $2^k$ for some $k \geq 2$?
-/
@[category research open, question, AMS 5]
theorem erdos_64 :
    ∀ (V : Type*) (G : SimpleGraph V) [Fintype V] [DecidableRel G.Adj],
        G.minDegree ≥ 3 → ∃ (k : ℕ) (v : V) (c : G.Walk v v),
            k ≥ 2 ∧ c.IsCycle ∧ c.length = 2^k := by
  sorry

/--
The case of minimum degree at least $4$ and diameter at most $3$, proved by Temeller [Te26]: such a
graph contains a cycle of length $4$ or $8$. This extends Carr's theorem for diameter $2$ [Ca25].
Diameter at most $3$ is written as `G.ediam ≤ 3`; a disconnected graph has infinite `ediam`, so the
hypothesis includes connectivity.
-/
@[category research solved, AMS 5, formal_proof using lean4 at
  "https://palomar-registry.org/entry.html?id=PALOMAR-2026-11-28-000017"]
theorem erdos_64.variants.minDegree_ge_four_ediam_le_three_four_or_eight :
    ∀ (V : Type*) (G : SimpleGraph V) [Fintype V] [DecidableRel G.Adj],
        G.minDegree ≥ 4 → G.ediam ≤ 3 → ∃ (v : V) (c : G.Walk v v),
            c.IsCycle ∧ (c.length = 4 ∨ c.length = 8) := by
  sorry

/--
Consequently `erdos_64` holds for graphs of minimum degree at least $4$ and diameter at most $3$
[Te26].
-/
@[category research solved, AMS 5, formal_proof using lean4 at
  "https://palomar-registry.org/entry.html?id=PALOMAR-2026-11-28-000017"]
theorem erdos_64.variants.minDegree_ge_four_ediam_le_three :
    ∀ (V : Type*) (G : SimpleGraph V) [Fintype V] [DecidableRel G.Adj],
        G.minDegree ≥ 4 → G.ediam ≤ 3 → ∃ (k : ℕ) (v : V) (c : G.Walk v v),
            k ≥ 2 ∧ c.IsCycle ∧ c.length = 2^k := by
  sorry

/-- A graph `G` avoids cycles of length $2^m$ for all $2 \le m \le k$. -/
def AvoidsPowerOfTwoCyclesUpTo {V : Type*} (G : SimpleGraph V) (k : ℕ) : Prop :=
  ∀ m, 2 ≤ m → m ≤ k → ∀ (v : V) (c : G.Walk v v), c.IsCycle → c.length ≠ 2 ^ m

/-- The Erdős–Gyárfás cubic extremal function $f(k)$: the smallest order $n > 0$ of a $3$-regular
graph containing no cycle of length $2^m$ for $2 \le m \le k$ (or `0` if none exists). -/
noncomputable def minCubicOrderAvoiding (k : ℕ) : ℕ :=
  sInf {n : ℕ | 0 < n ∧ ∃ (G : SimpleGraph (Fin n)) (_ : DecidableRel G.Adj),
    G.IsRegularOfDegree 3 ∧ AvoidsPowerOfTwoCyclesUpTo G k}

/-- Any embedding of four pairwise-adjacent vertices into `G` yields a cycle of length $2^2 = 4$. -/
@[category API, AMS 5]
theorem four_cycle_of_forall_ne_adj {V : Type*} {G : SimpleGraph V}
    (e : Fin 4 ↪ V) (hadj : ∀ i j : Fin 4, i ≠ j → G.Adj (e i) (e j)) :
    ∃ (k : ℕ) (v : V) (c : G.Walk v v),
      k ≥ 2 ∧ c.IsCycle ∧ c.length = 2 ^ k := by
  have h01 : G.Adj (e 0) (e 1) := hadj 0 1 (by decide)
  have h12 : G.Adj (e 1) (e 2) := hadj 1 2 (by decide)
  have h23 : G.Adj (e 2) (e 3) := hadj 2 3 (by decide)
  have h30 : G.Adj (e 3) (e 0) := hadj 3 0 (by decide)
  let c : G.Walk (e 0) (e 0) := .cons h01 (.cons h12 (.cons h23 (.cons h30 .nil)))
  refine ⟨2, e 0, c, le_rfl, ?_, rfl⟩
  rw [SimpleGraph.Walk.isCycle_def, SimpleGraph.Walk.isTrail_def]
  refine ⟨?_, by dsimp [c]; rintro ⟨⟩, ?_⟩
  · simp only [c, SimpleGraph.Walk.edges_cons, SimpleGraph.Walk.edges_nil,
      List.nodup_cons, List.mem_cons, List.not_mem_nil, or_false, Sym2.eq_iff,
      EmbeddingLike.apply_eq_iff_eq, List.nodup_nil, and_true]
    decide
  · simp only [c, SimpleGraph.Walk.support_cons, SimpleGraph.Walk.support_nil,
      List.tail_cons, List.nodup_cons, List.mem_cons, List.not_mem_nil, or_false,
      EmbeddingLike.apply_eq_iff_eq, List.nodup_nil, and_true]
    decide

/-- Every complete graph on at least $4$ vertices contains a cycle of length $2^2 = 4$. -/
@[category API, AMS 5]
theorem erdos_64.variants.completeGraph {V : Type*} [Fintype V] (hV : 4 ≤ Fintype.card V) :
    ∃ (k : ℕ) (v : V) (c : (⊤ : SimpleGraph V).Walk v v),
      k ≥ 2 ∧ c.IsCycle ∧ c.length = 2 ^ k := by
  classical
  let embFin : Fin 4 ↪ Fin (Fintype.card V) := Fin.castLEEmb hV
  let emb : Fin 4 ↪ V := embFin.trans (Fintype.equivFin V).symm.toEmbedding
  exact four_cycle_of_forall_ne_adj emb fun i j hij ↦ by
    simp [SimpleGraph.top_adj, emb.injective.ne hij]

/-- Base case $|V| \le 4$ of Erdős Problem 64: every finite graph on at most $4$ vertices with
minimum degree at least $3$ has $|V| = 4$, is complete, and contains a $4$-cycle ($k = 2$). -/
@[category API, AMS 5]
theorem erdos_64.variants.card_le_four (V : Type*) (G : SimpleGraph V)
    [Fintype V] [DecidableRel G.Adj] (hcard : Fintype.card V ≤ 4) (hdeg : G.minDegree ≥ 3) :
    ∃ (k : ℕ) (v : V) (c : G.Walk v v),
      k ≥ 2 ∧ c.IsCycle ∧ c.length = 2 ^ k := by
  classical
  have hne : Nonempty V := by
    by_contra hempty
    rw [not_nonempty_iff] at hempty
    have h0 : G.minDegree = 0 := by simp [SimpleGraph.minDegree]
    omega
  obtain ⟨v₀⟩ := hne
  have hlt : 3 < Fintype.card V := lt_of_le_of_lt (hdeg.trans (G.minDegree_le_degree v₀))
    (G.degree_lt_card_verts v₀)
  have hcard4 : Fintype.card V = 4 := by omega
  have hadj_all : ∀ u w : V, u ≠ w → G.Adj u w := by
    intro u w huw
    have hsub : G.neighborFinset u ⊆ Finset.univ.erase u := by
      intro x hx
      exact Finset.mem_erase.mpr ⟨(G.ne_of_adj ((G.mem_neighborFinset u x).mp hx)).symm,
        Finset.mem_univ x⟩
    have herase_card : (Finset.univ.erase u).card = 3 := by
      rw [Finset.card_erase_of_mem (Finset.mem_univ u), Finset.card_univ, hcard4]
    have hdeg_u : 3 ≤ (G.neighborFinset u).card := by
      rw [G.card_neighborFinset_eq_degree]
      exact hdeg.trans (G.minDegree_le_degree u)
    have heq : G.neighborFinset u = Finset.univ.erase u :=
      Finset.eq_of_subset_of_card_le hsub (by omega)
    have hw : w ∈ G.neighborFinset u := by
      rw [heq]
      exact Finset.mem_erase.mpr ⟨huw.symm, Finset.mem_univ w⟩
    exact (G.mem_neighborFinset u w).mp hw
  let eqv : Fin 4 ≃ V := (Fintype.equivOfCardEq (by simp [hcard4])).symm
  exact four_cycle_of_forall_ne_adj eqv.toEmbedding fun i j hij ↦
    hadj_all _ _ (eqv.injective.ne hij)

/-- Garcia [Ga26] proved via SAT/DRAT that every finite graph on at most $23$ vertices with
minimum degree at least $3$ contains a cycle of length $4$ or $8$. -/
@[category research solved, AMS 5]
theorem erdos_64.variants.card_le_23 (V : Type*) (G : SimpleGraph V)
    [Fintype V] [DecidableRel G.Adj] (hcard : Fintype.card V ≤ 23) (hdeg : G.minDegree ≥ 3) :
    ∃ (k : ℕ) (v : V) (c : G.Walk v v),
      k ≥ 2 ∧ k ≤ 3 ∧ c.IsCycle ∧ c.length = 2 ^ k := by
  sorry

/-- The Petersen graph ($10$ vertices) is the smallest cubic graph containing no $4$-cycle,
so $f(2) = 10$; see [Ga26]. (Garcia also records $f(3) = 24$, due to Markström [Ma04].) -/
@[category research solved, AMS 5]
theorem erdos_64.variants.f2_eq_10 : minCubicOrderAvoiding 2 = 10 := by
  sorry

/-- Henry [He26] constructed an explicit cubic graph on $370$ vertices with no cycle of length
$4$, $8$, $16$ or $32$, showing $f(5) \le 370$ and improving the bound $f(5) \le 450$ [Ga26].
An independently constructed witness is archived at
https://github.com/alpalbayrak91-boop/erdos-kucuk-degerler/releases/tag/v2.0.0-frontier-2026.
Henry [He26] also reports $f(6) \le 10{,}522$, conditional on an externally reported
$702$-vertex cubic graph of girth $16$; that bound is not stated formally here. -/
@[category research solved, AMS 5]
theorem erdos_64.variants.f5_le_370 :
    ∃ (G : SimpleGraph (Fin 370)) (_ : DecidableRel G.Adj),
      G.IsRegularOfDegree 3 ∧ AvoidsPowerOfTwoCyclesUpTo G 5 := by
  sorry


end Erdos64
