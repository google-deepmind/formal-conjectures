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
# Burr's conjecture on oriented trees in high-chromatic digraphs

*References:*
* [Bu80] Burr, S. A. (1980). "Subtrees of directed graphs and hypergraphs." In *Proceedings of the
  Eleventh Southeastern Conference on Combinatorics, Graph Theory and Computing*, Congressus
  Numerantium 28, pp. 227--239.
* [BGR24] Bessy, S., Gonçalves, D. and Reinald, A. (2024). "Oriented trees in
  O(k √k)-chromatic digraphs, a subquadratic bound for Burr's conjecture."
  [arXiv:2402.19351](https://arxiv.org/abs/2402.19351)
-/

@[expose] public section

open SimpleGraph Digraph

namespace BurrOrientedTreeConjecture

/-- An **oriented tree**: a digraph that is an orientation of a tree. -/
def IsOrientedTree {W : Type*} (D : Digraph W) : Prop :=
  ∃ T : SimpleGraph W, T.IsTree ∧ D.IsOrientation T

/-- The **underlying undirected simple graph** of a digraph `D`. -/
def underlyingGraph {V : Type*} (D : Digraph V) : SimpleGraph V where
  Adj u v := u ≠ v ∧ (D.Adj u v ∨ D.Adj v u)
  symm := ⟨fun _ _ h => ⟨h.1.symm, h.2.symm⟩⟩
  loopless := ⟨fun _ h => h.1 rfl⟩

/-- The digraph `D` **embeds** in `D'`: there is an injective digraph homomorphism `D →g D'`. -/
def Embeds {W V : Type*} [Fintype W] [DecidableEq W] [Fintype V] [DecidableEq V]
    (D : Digraph W) (D' : Digraph V) : Prop :=
  ∃ f : D →g D', Function.Injective f

/--
**Burr's oriented tree conjecture (Burr [Bu80]).**

For every `k ≥ 2`, every finite loopless directed graph whose underlying undirected graph has
chromatic number at least `2k - 2` contains every oriented tree on `k` vertices as a subgraph.
-/
@[category research open, AMS 5]
theorem burr_oriented_tree_conjecture :
    ∀ (k : ℕ), 2 ≤ k →
      ∀ {W : Type} [Fintype W] [DecidableEq W] (T : Digraph W) [DecidableRel T.Adj],
        Fintype.card W = k → IsOrientedTree T →
        ∀ {V : Type} [Fintype V] [DecidableEq V] (G : Digraph V) [DecidableRel G.Adj],
          (∀ v, ¬ G.Adj v v) →
          ((2 * k - 2 : ℕ) : ℕ∞) ≤ (underlyingGraph G).chromaticNumber →
          Embeds T G := by
  sorry

/--
**Burr (1980): chromatic number at least `(k - 1)²` suffices.**

For every $k \ge 3$, every finite loopless directed graph whose underlying undirected graph has
chromatic number at least $(k - 1)^2$ contains every oriented tree on $k$ vertices as a subgraph.

*Reference:* [Bu80].
-/
@[category research solved, AMS 5]
theorem burr_oriented_tree_conjecture.variants.burr_quadratic :
    ∀ (k : ℕ), 3 ≤ k →
      ∀ {W : Type} [Fintype W] [DecidableEq W] (T : Digraph W) [DecidableRel T.Adj],
        Fintype.card W = k → IsOrientedTree T →
        ∀ {V : Type} [Fintype V] [DecidableEq V] (G : Digraph V) [DecidableRel G.Adj],
          (∀ v, ¬ G.Adj v v) →
          (((k - 1) ^ 2 : ℕ) : ℕ∞) ≤ (underlyingGraph G).chromaticNumber →
          Embeds T G := by
  sorry

/-- The single directed arc `0 → 1` on `Fin 2`. -/
def singleArc : Digraph (Fin 2) where
  Adj u v := u = 0 ∧ v = 1

@[category test, AMS 5]
theorem singleArc_isOrientedTree : IsOrientedTree singleArc := by
  refine ⟨⊤, ?_, ?_, ?_⟩
  · refine ⟨?_, ?_⟩
    · refine ⟨fun u v => ?_⟩
      by_cases h : u = v
      · subst h; exact SimpleGraph.Reachable.refl u
      · exact SimpleGraph.Adj.reachable h
    · intro u p hp
      have hlen := hp.three_le_length
      have hnodup := hp.support_nodup
      have hcard : p.support.tail.length ≤ Fintype.card (Fin 2) :=
        List.Nodup.length_le_card hnodup
      simp only [SimpleGraph.Walk.length_support, List.length_tail, Fintype.card_fin] at hcard
      omega
  · intro u v ⟨hu, hv⟩; subst hu; subst hv; decide
  · intro u v huv
    fin_cases u <;> fin_cases v <;> simp_all [singleArc]

@[category test, AMS 5]
theorem burr_case_k_eq_two {V : Type} [Fintype V] [DecidableEq V]
    (G : Digraph V) (hchi : (2 : ℕ∞) ≤ (underlyingGraph G).chromaticNumber) :
    Embeds singleArc G := by
  have hnot1 : ¬ (underlyingGraph G).Colorable 1 := by
    intro h1
    have hle : (underlyingGraph G).chromaticNumber ≤ 1 := h1.chromaticNumber_le
    have h21 : (2 : ℕ∞) ≤ 1 := le_trans hchi hle
    norm_num at h21
  have hedge : ∃ u v : V, u ≠ v ∧ G.Adj u v := by
    by_contra hno
    push Not at hno
    apply hnot1
    refine ⟨SimpleGraph.Coloring.mk (fun _ => (0 : Fin 1)) ?_⟩
    intro u v ⟨hne, h⟩
    rcases h with huv | hvu
    · exact False.elim (hno u v hne huv)
    · exact False.elim (hno v u hne.symm hvu)
  rcases hedge with ⟨u, v, huv, hadj⟩
  refine ⟨⟨fun i => if i = 0 then u else v, ?_⟩, ?_⟩
  · intro a b ⟨ha, hb⟩; subst ha; subst hb; simpa using hadj
  · intro a b hab; fin_cases a <;> fin_cases b <;> simp_all

end BurrOrientedTreeConjecture
