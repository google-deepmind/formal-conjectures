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
# The Merino–Welsh conjecture for simple graphs (1999)

*References:*
* [MW99] Merino, C. and Welsh, D. J. A. (1999). "Forests, colorings and acyclic orientations of
  the square lattice." *Ann. Comb.* 3, pp. 417--429.
* [CM09] Conde, R. and Merino, C. (2009). "Comparing the number of acyclic and totally cyclic
  orientations with that of spanning trees of a graph." *Int. J. Math. Comb.* 2, pp. 79--89.
* [NR14] Noble, S. D. and Royle, G. F. (2014). "The Merino–Welsh conjecture holds for
  series-parallel graphs." *European J. Combin.* 38, pp. 24--35,
  [arXiv:1303.6416](https://arxiv.org/abs/1303.6416).
* [BCCP24] Beke, C., Csáji, G. K., Csikvári, P. and Pituk, S. (2024). "The Merino–Welsh conjecture
  is false for matroids." *Adv. Math.* 446, 109674,
  [arXiv:2311.01932](https://arxiv.org/abs/2311.01932).

For a finite connected bridgeless graph $G$, let $\alpha(G) = T_G(2, 0)$ be the number of acyclic
orientations of $G$, $\alpha^*(G) = T_G(0, 2)$ be the number of totally cyclic orientations of
$G$, and $\tau(G) = T_G(1, 1)$ be the number of spanning trees of $G$. Merino and Welsh [MW99]
conjectured that $\max(\alpha(G), \alpha^*(G)) \ge \tau(G)$ for all loopless bridgeless
multigraphs (see [NR14, Conjecture 1.1] and the digon example immediately following
[NR14, Conjecture 1.3]).

Here we formalize the **simple-graph case** of the conjecture (restricting to `SimpleGraph`,
which excludes parallel edges). While the matroid generalization was disproved by Beke, Csáji,
Csikvári, and Pituk [BCCP24], both the multigraph conjecture and this simple-graph restriction
remain open; the series-parallel case was proved by Noble and Royle [NR14].
-/

@[expose] public section

open SimpleGraph

namespace MerinoWelshConjecture

/--
**The Merino–Welsh conjecture for simple graphs (1999).**

For every finite connected bridgeless simple graph $G$, the number of spanning trees of $G$ is
at most the maximum of the number of acyclic orientations and the number of totally cyclic
orientations of $G$:
$$\tau(G) \le \max(\alpha(G), \alpha^*(G)).$$
-/
@[category research open, AMS 5]
theorem merino_welsh_conjecture :
    ∀ {V : Type} [Fintype V] (G : SimpleGraph V),
      G.Connected → (∀ e ∈ G.edgeSet, ¬ G.IsBridge e) →
      G.spanningTrees ≤ max G.acyclicOrientations G.totallyCyclicOrientations := by
  sorry

/-- The Merino–Welsh inequality holds for the one-vertex graph. -/
@[category test, AMS 5]
theorem merino_welsh_unique {V : Type*} [Unique V] (G : SimpleGraph V) :
    G.spanningTrees ≤ max G.acyclicOrientations G.totallyCyclicOrientations := by
  have hsub : Subsingleton { T : G.Subgraph // T.IsSpanning ∧ T.coe.IsTree } := by
    refine ⟨fun ⟨T₁, hS₁, _⟩ ⟨T₂, hS₂, _⟩ => Subtype.ext ?_⟩
    ext v w
    · exact ⟨fun _ => hS₂ v, fun _ => hS₁ v⟩
    · exact ⟨fun h => absurd (Subsingleton.elim v w) (G.ne_of_adj (T₁.adj_sub h)),
        fun h => absurd (Subsingleton.elim v w) (G.ne_of_adj (T₂.adj_sub h))⟩
  have h1 : G.spanningTrees ≤ 1 := by
    by_cases hne : Nonempty { T : G.Subgraph // T.IsSpanning ∧ T.coe.IsTree }
    · have : Unique { T : G.Subgraph // T.IsSpanning ∧ T.coe.IsTree } :=
        uniqueOfSubsingleton (Classical.arbitrary _)
      exact le_of_eq Nat.card_unique
    · have : IsEmpty { T : G.Subgraph // T.IsSpanning ∧ T.coe.IsTree } :=
        not_nonempty_iff.mp hne
      simp [SimpleGraph.spanningTrees]
  exact le_trans h1 (le_trans (one_le_acyclicOrientations G) (le_max_left _ _))

/-- The triangle `K₃` is connected, bridgeless, and admits a totally cyclic orientation. -/
@[category test, AMS 5]
theorem triangle_bridgeless_and_totallyCyclic :
    (⊤ : SimpleGraph (Fin 3)).Connected ∧
    (∀ e ∈ (⊤ : SimpleGraph (Fin 3)).edgeSet, ¬ (⊤ : SimpleGraph (Fin 3)).IsBridge e) ∧
    ∃ o : Orientation (⊤ : SimpleGraph (Fin 3)), o.IsTotallyCyclic := by
  refine ⟨?_, ?_, ?_⟩
  · refine ⟨fun x y => ?_⟩
    by_cases hxy : x = y
    · subst hxy; exact Reachable.refl _
    · exact Adj.reachable hxy
  · intro e he hbr
    induction e using Sym2.ind with
    | _ u v =>
      have huv : u ≠ v := by simpa using he
      rw [SimpleGraph.isBridge_iff] at hbr
      have hex : ∃ w : Fin 3, w ≠ u ∧ w ≠ v := by
        fin_cases u <;> fin_cases v <;> simp at huv ⊢
        all_goals decide
      obtain ⟨w, hwu, hwv⟩ := hex
      apply hbr
      have h1 : ((⊤ : SimpleGraph (Fin 3)).deleteEdges {s(u, v)}).Adj u w := by
        simp [hwu.symm, hwv, huv]
      have h2 : ((⊤ : SimpleGraph (Fin 3)).deleteEdges {s(u, v)}).Adj w v := by
        simp [hwv, hwu]
      exact h1.reachable.trans h2.reachable
  · let dir : Fin 3 → Fin 3 → Prop := fun a b => b = a + 1
    refine ⟨⟨dir, ?_, ?_, ?_⟩, ?_⟩
    · intro u v h; fin_cases u <;> fin_cases v <;> simp [dir] at h ⊢
    · intro u v h1 h2; fin_cases u <;> fin_cases v <;> simp [dir] at h1 h2
    · intro u v h; fin_cases u <;> fin_cases v <;> simp [dir] at h ⊢
    · intro u v huv
      have h1 : dir v (v + 1) := rfl
      have h2 : dir (v + 1) u := by
        fin_cases u <;> fin_cases v <;> simp [dir] at huv ⊢
      exact Relation.TransGen.head h1 (Relation.TransGen.single h2)

end MerinoWelshConjecture
