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
# The Hoàng–McDiarmid conjecture on 2-divisions

A *2-division* of a graph is a partition of its vertices into two classes such that no maximum
clique is contained in one class. Hoàng and McDiarmid [HM02] conjectured that every graph with an
edge and no induced odd cycle of length at least $5$ has a 2-division. They proved it for
claw-free graphs. It is also known for perfect graphs, for banner-free graphs [Ho18] and for
dart-free graphs [DSX22]. This is Problem 49 in Bondy and Murty's *Graph Theory* [BM08].

*References:*
* [Open Problem Garden](https://www.openproblemgarden.org/op/2_colouring_a_graph_without_a_monochromatic_maximum_clique)
* [HM02] Hoàng, C. T. and McDiarmid, C. (2002). "On the divisibility of graphs."
  *Discrete Math.* 242, pp. 145--156.
* [BM08] Bondy, J. A. and Murty, U. S. R. (2008). *Graph Theory*. Springer.
* [Ho18] Hoàng, C. T. (2018). "On the structure of (banner, odd hole)-free graphs."
  *J. Graph Theory* 89, pp. 395--412. [arXiv:1510.02324](https://arxiv.org/abs/1510.02324)
* [DSX22] Dong, W., Song, J. and Xu, B. (2022). "2-divisibility of some odd hole free graphs."
  *Acta Math. Appl. Sin. Engl. Ser.* 38, pp. 710--718.
  [doi:10.1007/s10255-022-1110-8](https://doi.org/10.1007/s10255-022-1110-8)
-/

@[expose] public section

open SimpleGraph

namespace HoangMcDiarmidConjecture

variable {V : Type*}

/-- `G` has no induced odd cycle of length at least `5`. -/
def OddHoleFree (G : SimpleGraph V) : Prop :=
  ∀ n, 2 ≤ n → ¬ cycleGraph (2 * n + 1) ⊴ G

/-- `G` has a 2-division: a colouring of the vertices with two colours in which no maximum clique
is monochromatic. The colouring need not be proper. -/
def HasTwoDivision [Fintype V] (G : SimpleGraph V) : Prop :=
  ∃ c : V → Bool, ∀ s : Finset V, G.IsMaximumClique s → ∃ u ∈ s, ∃ v ∈ s, c u ≠ c v

/--
**The Hoàng–McDiarmid conjecture** [HM02]. If $G$ is a finite graph with at least one edge and no
induced odd cycle of length at least $5$, then the vertices of $G$ have a $2$-colouring in which
no maximum clique is monochromatic.

The graph must have an edge: in an edgeless graph every vertex is a maximum clique.
-/
@[category research open, AMS 5]
theorem hoang_mcdiarmid_conjecture (V : Type) [Fintype V] (G : SimpleGraph V) (hE : G ≠ ⊥)
    (hG : OddHoleFree G) : HasTwoDivision G := by
  sorry

/-- An edgeless graph with a vertex has no 2-division, so the hypothesis `G ≠ ⊥` is needed. -/
@[category test, AMS 5]
theorem not_hasTwoDivision_bot [Fintype V] [Nonempty V] :
    ¬ HasTwoDivision (⊥ : SimpleGraph V) := by
  rintro ⟨c, hc⟩
  obtain ⟨v⟩ := ‹Nonempty V›
  obtain ⟨u, hu, w, hw, h⟩ := hc {v} ⟨by simp, fun t ht => by
    rw [Finset.card_singleton, Finset.card_le_one]
    intro a ha b hb
    by_contra hab
    exact ht ha hb hab⟩
  simp only [Finset.mem_singleton] at hu hw
  exact h (by rw [hu, hw])

/-- A bipartite graph with an edge has a 2-division. -/
@[category test, AMS 5]
theorem hasTwoDivision_of_isBipartite [Fintype V] {G : SimpleGraph V} (hE : G ≠ ⊥)
    (hG : G.IsBipartite) : HasTwoDivision G := by
  classical
  obtain ⟨c⟩ := hG
  obtain ⟨a, b, hab⟩ := ne_bot_iff_exists_adj.mp hE
  refine ⟨fun v => decide (c v = 0), fun s hs => ?_⟩
  have h2 : 1 < s.card := by
    have := hs.maximum {a, b} (by simp [isClique_iff, hab])
    rw [Finset.card_pair hab.ne] at this
    omega
  obtain ⟨u, hu, v, hv, huv⟩ := Finset.one_lt_card.mp h2
  refine ⟨u, hu, v, hv, ?_⟩
  have h := c.valid (hs.isClique hu hv huv)
  have key : ∀ x y : Fin 2, x ≠ y → decide (x = 0) ≠ decide (y = 0) := by decide
  exact key _ _ h

/-- An odd cycle of length at least $5$ has no 2-division, so the conjecture characterises the
graphs all of whose induced subgraphs with an edge have a 2-division. -/
@[category test, AMS 5]
theorem not_hasTwoDivision_cycleGraph {n : ℕ} (hn : 2 ≤ n) :
    ¬ HasTwoDivision (cycleGraph (2 * n + 1)) := by
  classical
  rintro ⟨c, hc⟩
  obtain ⟨m, rfl⟩ : ∃ m, n = m + 2 := ⟨n - 2, by omega⟩
  have hclique : ∀ t : Finset (Fin (2 * (m + 2) + 1)),
      (cycleGraph (2 * (m + 2) + 1)).IsClique t → t.card ≤ 2 := by
    intro t ht
    by_contra! h
    obtain ⟨x, y, z, hx, hy, hz, hxy, hxz, hyz⟩ := Finset.two_lt_card_iff.mp h
    have hval : ∀ u v : Fin (2 * (m + 2) + 1), (u - v).val = 1 →
        u.val = v.val + 1 ∨ (u.val = 0 ∧ v.val = 2 * (m + 2)) := by
      intro u v h
      rcases le_or_gt v u with huv | huv
      · rw [Fin.sub_val_of_le huv] at h
        omega
      · rw [Fin.coe_sub_iff_lt.mpr huv] at h
        omega
    have h1 := (cycleGraph_adj'.mp (ht hx hy hxy)).imp (hval x y) (hval y x)
    have h2 := (cycleGraph_adj'.mp (ht hx hz hxz)).imp (hval x z) (hval z x)
    have h3 := (cycleGraph_adj'.mp (ht hy hz hyz)).imp (hval y z) (hval z y)
    omega
  have hadj : ∀ u v, (cycleGraph (2 * (m + 2) + 1)).Adj u v → c u ≠ c v := by
    intro u v huv
    obtain ⟨a, ha, b, hb, hab⟩ := hc {u, v}
      ⟨by simp [isClique_iff, huv], fun t ht => by
        rw [Finset.card_pair huv.ne]; exact hclique t ht⟩
    simp only [Finset.mem_insert, Finset.mem_singleton] at ha hb
    rcases ha with rfl | rfl <;> rcases hb with rfl | rfl <;> simp_all [eq_comm]
  have hcol : (cycleGraph (2 * (m + 2) + 1)).Colorable 2 := by
    simpa using (Coloring.mk c fun {u v} h => hadj u v h).colorable
  have h3 := chromaticNumber_cycleGraph_of_odd (2 * (m + 2) + 1) (by omega) ⟨m + 2, rfl⟩
  have := hcol.chromaticNumber_le
  rw [h3] at this
  exact absurd this (by decide)

end HoangMcDiarmidConjecture
