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
# The Fu–Huang–Rodger conjecture

*References:*
* [FHR97] H. L. Fu, K. C. Huang and C. A. Rodger, *Connectivity of cages*,
  J. Graph Theory 24 (1997), 187–191.
* [JM98] T. Jiang and D. Mubayi, *Connectivity and separating sets of cages*,
  J. Graph Theory 29 (1998), 35–44.
* [DR99] M. Daven and C. A. Rodger, *$(k,g)$-cages are 3-connected*,
  Discrete Math. 199 (1999), 207–215.
* [XWW02] B. Xu, P. Wang and J. Wang, *On the connectivity of $(4,g)$-cages*,
  Ars Combin. 64 (2002), 181–192.
* [We] D. B. West, *Open Problems – Graph Theory and Combinatorics*,
  [Cages](https://dwest.web.illinois.edu/openp/).
* [LMR25] R. Lukoťka, E. Máčajová and J. Rajník, *Cages and cyclic connectivity*,
  [arXiv:2503.07400](https://arxiv.org/abs/2503.07400).

A $(k,g)$-cage is a $k$-regular graph of girth $g$ with the fewest vertices.
Fu, Huang and Rodger conjectured that every $(k,g)$-cage is $k$-connected.
They proved the case $k = 3$. Jiang–Mubayi and Daven–Rodger proved that every
cage with $k \ge 3$ is $3$-connected, and Xu–Wang–Wang proved that every
$(4,g)$-cage is $4$-connected. The general statement remains open.
-/

@[expose] public section

open SimpleGraph

namespace FuHuangRodgerConjecture

variable {V : Type*}

/-- A finite graph is $k$-regular when every vertex has degree $k$. -/
def IsKRegular [Fintype V] (G : SimpleGraph V) [DecidableRel G.Adj] (k : ℕ) : Prop :=
  G.IsRegularOfDegree k

/-- The girth of `G` is the length of a shortest cycle. Mathlib's `SimpleGraph.girth`
returns $0$ when `G` is acyclic. -/
noncomputable def Girth {α : Type*} (G : SimpleGraph α) : ℕ :=
  G.girth

/-- A $(k,g)$-graph is a finite $k$-regular graph of girth $g$. The hypothesis
$3 \le g$ excludes the junk value $0$ of Mathlib's girth on acyclic graphs. -/
def IsKGGraph [Fintype V] (G : SimpleGraph V) [DecidableRel G.Adj] (k g : ℕ) : Prop :=
  3 ≤ g ∧ IsKRegular G k ∧ Girth G = g

/-- A $(k,g)$-cage is a $(k,g)$-graph whose order is at most the order of every
$(k,g)$-graph. -/
def IsCage [Fintype V] (G : SimpleGraph V) [DecidableRel G.Adj] (k g : ℕ) : Prop :=
  IsKGGraph G k g ∧
    ∀ {W : Type} [Fintype W] (H : SimpleGraph W) [DecidableRel H.Adj],
      IsKGGraph H k g → Fintype.card V ≤ Fintype.card W

/--
**The Fu–Huang–Rodger conjecture (1997).**

Every $(k,g)$-cage with $k \ge 3$ and $g \ge 3$ is $k$-connected.
-/
@[category research open, AMS 5]
theorem fu_huang_rodger_conjecture :
    ∀ (k g : ℕ), 3 ≤ k → 3 ≤ g →
      ∀ {V : Type} [Fintype V] [DecidableEq V] (G : SimpleGraph V) [DecidableRel G.Adj],
        IsCage G k g → IsKConnected G k := by
  sorry

/-- Mathlib's girth is $0$ on an acyclic graph. -/
@[category API, AMS 5]
lemma girth_eq_zero_of_isAcyclic {α : Type*} {G : SimpleGraph α} (h : G.IsAcyclic) :
    Girth G = 0 :=
  girth_eq_zero.2 h

/-- A graph on at most $k$ vertices is not $k$-connected. -/
@[category API, AMS 5]
lemma not_isKConnected_of_card_le_k [Fintype V] {G : SimpleGraph V} {k : ℕ}
    (h : Fintype.card V ≤ k) : ¬ IsKConnected G k :=
  not_isKConnected_of_card_le h

/-- $K_4$ is $3$-regular. -/
@[category API, AMS 5]
lemma isKRegular_completeGraph_four : IsKRegular (⊤ : SimpleGraph (Fin 4)) 3 :=
  IsRegularOfDegree.top

/-- $K_4$ has girth $3$. -/
@[category API, AMS 5]
lemma girth_completeGraph_four : Girth (⊤ : SimpleGraph (Fin 4)) = 3 :=
  girth_top (by
    rw [ENat.card_eq_coe_fintype_card]
    exact_mod_cast (by decide : 3 ≤ Fintype.card (Fin 4)))

/-- $K_4$ is a $(3,3)$-graph. -/
@[category API, AMS 5]
lemma isKGGraph_completeGraph_four : IsKGGraph (⊤ : SimpleGraph (Fin 4)) 3 3 :=
  ⟨by decide, isKRegular_completeGraph_four, girth_completeGraph_four⟩

/-- A $3$-regular graph of girth $3$ has at least four vertices. -/
@[category API, AMS 5]
lemma four_le_card_of_isKGGraph_three_three [Fintype V] (G : SimpleGraph V)
    [DecidableRel G.Adj] (h : IsKGGraph G 3 3) : 4 ≤ Fintype.card V := by
  have hnac : ¬ G.IsAcyclic := by
    rw [← girth_eq_zero]
    have : G.girth = 3 := h.2.2
    omega
  obtain ⟨v, _, _, _⟩ := exists_girth_eq_length.mpr hnac
  have hdeg : G.degree v = 3 := h.2.1 v
  have : G.degree v < Fintype.card V := G.degree_lt_card_verts v
  omega

/-- $K_4$ is a $(3,3)$-cage. -/
@[category API, AMS 5]
lemma isCage_completeGraph_four : IsCage (⊤ : SimpleGraph (Fin 4)) 3 3 := by
  refine ⟨isKGGraph_completeGraph_four, ?_⟩
  intro W _ H _ hH
  simpa using four_le_card_of_isKGGraph_three_three H hH

/-- $K_4$ is $3$-connected. -/
@[category API, AMS 5]
lemma isKConnected_completeGraph_four : IsKConnected (⊤ : SimpleGraph (Fin 4)) 3 := by
  refine ⟨by simp, ?_⟩
  intro S hS
  have hSc : S.card ≤ 2 := Nat.lt_succ_iff.mp hS
  have hcard : 1 < Fintype.card { v : Fin 4 // v ∈ ((S : Set (Fin 4))ᶜ) } := by
    have hrem : Fintype.card { v : Fin 4 // v ∉ S } = 4 - S.card := by
      simp [Fintype.card_subtype_compl]
    have : Fintype.card { v : Fin 4 // v ∈ ((S : Set (Fin 4))ᶜ) } = 4 - S.card := by
      simp
    omega
  have : Nontrivial { v : Fin 4 // v ∈ ((S : Set (Fin 4))ᶜ) } :=
    Fintype.one_lt_card_iff_nontrivial.mp hcard
  simp [induce_top]

/-- The $4$-cycle is not $4$-connected. -/
@[category API, AMS 5]
lemma not_isKConnected_cycleGraph_four : ¬ IsKConnected (cycleGraph 4) 4 :=
  not_isKConnected_of_card_le_k (by simp)

end FuHuangRodgerConjecture
