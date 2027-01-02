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
# The bipartite cage conjecture

*References:*
* [Wo82] P.-K. Wong, *Cages — a survey*, J. Graph Theory 6 (1982), 1–22.
* [EJ13] G. Exoo and R. Jajcay, *Dynamic cage survey*, Electron. J. Combin. (2013),
  Dynamic Survey 16.
* [EGJ+26] G. Exoo, J. Goedgebeur, J. Jooken, L. Stubbe and T. Van den Eede,
  *New small regular graphs of given girth: the cage problem and beyond*,
  Electron. J. Combin. 33 (2026), P3.48.
  [arXiv:2511.07247](https://arxiv.org/abs/2511.07247)
* [Fi26] S. Filipovski, *Every cage of girth six is bipartite*, 2026.
  [arXiv:2612.29653](https://arxiv.org/abs/2612.29653)

A $(k,g)$-cage is a $k$-regular graph of girth $g$ with the fewest vertices.
Harary conjectured that every cage of even girth is bipartite; Wong recorded
the same question. Girth $4$ is classical: the unique $(k,4)$-cage is
$K_{k,k}$. Filipovski proves the girth-$6$ case and the girth-$8$ and
girth-$12$ cases for all sufficiently large degrees. The statement for every
even girth remains open.
-/

@[expose] public section

open SimpleGraph

namespace BipartiteCageConjecture

variable {V : Type*}

/-- A finite graph is $k$-regular when every vertex has degree $k$. -/
def IsKRegular [Fintype V] (G : SimpleGraph V) [DecidableRel G.Adj] (k : ℕ) : Prop :=
  G.IsRegularOfDegree k

/-- The girth of $G$ is the length of a shortest cycle. Mathlib's `SimpleGraph.girth`
returns $0$ when $G$ is acyclic. -/
noncomputable def Girth {α : Type*} (G : SimpleGraph α) : ℕ :=
  G.girth

/-- A graph is bipartite when it is $2$-colourable. This is Mathlib's
`SimpleGraph.IsBipartite`. -/
def IsBipartiteGraph (G : SimpleGraph V) : Prop :=
  G.IsBipartite

/-- A $(k,g)$-graph is a finite $k$-regular graph of girth $g$. -/
def IsKGGraph [Fintype V] (G : SimpleGraph V) [DecidableRel G.Adj] (k g : ℕ) : Prop :=
  IsKRegular G k ∧ 3 ≤ g ∧ Girth G = g

/-- A $(k,g)$-cage is a $(k,g)$-graph whose order is at most the order of every
$(k,g)$-graph. -/
def IsCage [Fintype V] (G : SimpleGraph V) [DecidableRel G.Adj] (k g : ℕ) : Prop :=
  IsKGGraph G k g ∧
    ∀ {W : Type} [Fintype W] (H : SimpleGraph W) [DecidableRel H.Adj],
      IsKGGraph H k g → Fintype.card V ≤ Fintype.card W

/--
**The bipartite cage conjecture (Harary; Wong 1982).**

Every $(k,g)$-cage with even girth $g$ is bipartite.

*References:* [Wo82], [EJ13], [EGJ+26]. The cases $g = 4$ and $g = 6$, and the
cases $g \in \{8,12\}$ for all sufficiently large $k$, are known [Fi26].
-/
@[category research open, AMS 5]
theorem bipartite_cage_conjecture :
    ∀ (k g : ℕ), 2 ≤ k → Even g →
      ∀ {V : Type} [Fintype V] (G : SimpleGraph V) [DecidableRel G.Adj],
        IsCage G k g → IsBipartiteGraph G := by
  sorry

/-- A cage is regular of the prescribed degree. -/
@[category API, AMS 5]
theorem IsCage.isKRegular [Fintype V] {G : SimpleGraph V} [DecidableRel G.Adj] {k g : ℕ}
    (h : IsCage G k g) : IsKRegular G k :=
  h.1.1

/-- A cage has the prescribed girth. -/
@[category API, AMS 5]
theorem IsCage.girth_eq [Fintype V] {G : SimpleGraph V} [DecidableRel G.Adj] {k g : ℕ}
    (h : IsCage G k g) : Girth G = g :=
  h.1.2.2

/-- The $4$-cycle is $2$-regular. -/
@[category test, AMS 5]
theorem isKRegular_cycleGraph_four : IsKRegular (cycleGraph 4) 2 := by
  intro v
  exact cycleGraph_degree_three_le (n := 1) (v := v)

/-- The $4$-cycle has girth $4$. -/
@[category test, AMS 5]
theorem girth_cycleGraph_four : Girth (cycleGraph 4) = 4 := by
  have hcyc : (cycleGraph.cycle 1).IsCycle := cycleGraph.isCycle_cycle
  have hle : (cycleGraph 4).girth ≤ 4 := by
    simpa [cycleGraph.length_cycle] using hcyc.girth_le_length
  have hnac : ¬ (cycleGraph 4).IsAcyclic := fun h => h _ hcyc
  obtain ⟨u, w, hw, hlen⟩ := exists_girth_eq_length.mpr hnac
  have hge : 3 ≤ (cycleGraph 4).girth := three_le_girth hnac
  have hne : (cycleGraph 4).girth ≠ 3 := by
    intro h3
    have hlen3 : w.length = 3 := by omega
    obtain ⟨f⟩ := (cycleGraph_isContained_iff (n := 3) (by decide)).2 ⟨u, w, hw, hlen3⟩
    have htri : ∀ a b c : Fin 4,
        ¬ ((cycleGraph 4).Adj a b ∧ (cycleGraph 4).Adj b c ∧ (cycleGraph 4).Adj c a) := by
      decide
    exact htri (f 0) (f 1) (f 2) ⟨
      f.toHom.map_rel (by decide),
      f.toHom.map_rel (by decide),
      f.toHom.map_rel (by decide)⟩
  simp only [Girth]
  omega

/-- The $4$-cycle is a $(2,4)$-cage: every $2$-regular graph of girth $4$ has at
least four vertices. -/
@[category test, AMS 5]
theorem isCage_cycleGraph_four : IsCage (cycleGraph 4) 2 4 := by
  refine ⟨⟨isKRegular_cycleGraph_four, by norm_num, girth_cycleGraph_four⟩, ?_⟩
  intro W _ H _ hH
  have hnac : ¬ H.IsAcyclic := by
    rw [← girth_eq_zero]
    have hgirth : H.girth = 4 := hH.2.2
    omega
  obtain ⟨_, w, hw, hlen⟩ := exists_girth_eq_length.mpr hnac
  have hlen4 : w.length = 4 := by
    have hgirth : H.girth = 4 := hH.2.2
    omega
  have hcard : w.support.tail.length ≤ Fintype.card W :=
    hw.support_nodup.length_le_card
  have htail : w.support.tail.length = 4 := by
    rw [List.length_tail, Walk.length_support, hlen4]
  simpa [Fintype.card_fin, htail] using hcard

/-- Every even cycle is bipartite. -/
@[category test, AMS 5]
theorem isBipartiteGraph_cycleGraph_of_even {n : ℕ} (h : Even n) :
    IsBipartiteGraph (cycleGraph n) :=
  IsBipartite.cycleGraph_of_even h

/-- The complete bipartite graph $K_{k,k}$ is bipartite. -/
@[category test, AMS 5]
theorem isBipartiteGraph_completeBipartiteGraph_fin (k : ℕ) :
    IsBipartiteGraph (completeBipartiteGraph (Fin k) (Fin k)) :=
  IsBipartite.completeBipartiteGraph (Fin k) (Fin k)

end BipartiteCageConjecture
