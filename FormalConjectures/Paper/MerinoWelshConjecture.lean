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
# The Merino–Welsh conjecture for graphs (1999)

*References:*
* [MW99] Merino, C. and Welsh, D. J. A. (1999). "Forests, colorings and acyclic orientations of
  the square lattice." *Ann. Comb.* 3, pp. 417--429.
* [CM09] Conde, R. and Merino, C. (2009). "Comparing the number of acyclic and totally cyclic
  orientations with that of spanning trees of a graph." *Int. J. Math. Comb.* 2, pp. 79--89.
* [BCCP24] Beke, C., Csáji, G. K., Csikvári, P. and Pituk, S. (2024). "Short proof and
  generalizations of the Merino–Welsh conjecture for series-parallel graphs" / disproof of the
  matroid generalization (2023/2024).

For a finite connected bridgeless graph $G$, let $\alpha(G) = T_G(2, 0)$ be the number of acyclic
orientations of $G$, $\alpha^*(G) = T_G(0, 2)$ be the number of totally cyclic orientations of
$G$, and $\tau(G) = T_G(1, 1)$ be the number of spanning trees of $G$. Merino and Welsh [MW99]
conjectured that $\max(\alpha(G), \alpha^*(G)) \ge \tau(G)$. While the matroid generalization
was disproved by Beke, Csáji, Csikvári, and Pituk, the conjecture for graphs remains open.
-/

@[expose] public section

open SimpleGraph

namespace MerinoWelshConjecture

variable {V : Type*}

/-- An **orientation** of a simple graph `G` assigns a single direction to every edge of `G`. -/
@[ext]
structure Orientation (G : SimpleGraph V) where
  dir : V → V → Prop
  adj_of_dir : ∀ {u v}, dir u v → G.Adj u v
  asymm : ∀ {u v}, dir u v → ¬ dir v u
  total : ∀ {u v}, G.Adj u v → dir u v ∨ dir v u

/-- An orientation is **acyclic** if it contains no directed cycle. -/
def Orientation.IsAcyclic {G : SimpleGraph V} (o : Orientation G) : Prop :=
  ∀ v : V, ¬ Relation.TransGen o.dir v v

/-- An orientation is **totally cyclic** if every directed edge lies on a directed cycle
(equivalently, whenever `u → v`, there is a directed path from `v` to `u`). -/
def Orientation.IsTotallyCyclic {G : SimpleGraph V} (o : Orientation G) : Prop :=
  ∀ u v : V, o.dir u v → Relation.TransGen o.dir v u

/-- The number of acyclic orientations of `G`, equal to the Tutte evaluation $T_G(2, 0)$. -/
noncomputable def acyclicOrientations (G : SimpleGraph V) : ℕ :=
  Nat.card { o : Orientation G // o.IsAcyclic }

/-- The number of totally cyclic orientations of `G`, equal to the Tutte evaluation $T_G(0, 2)$. -/
noncomputable def totallyCyclicOrientations (G : SimpleGraph V) : ℕ :=
  Nat.card { o : Orientation G // o.IsTotallyCyclic }

/-- The number of spanning trees of `G`, equal to the Tutte evaluation $T_G(1, 1)$. -/
noncomputable def spanningTrees (G : SimpleGraph V) : ℕ :=
  Nat.card { T : G.Subgraph // T.IsSpanning ∧ T.coe.IsTree }

/--
**The Merino–Welsh conjecture for graphs (1999).**

For every finite connected bridgeless simple graph $G$, the number of spanning trees of $G$ is
at most the maximum of the number of acyclic orientations and the number of totally cyclic
orientations of $G$:
$$\tau(G) \le \max(\alpha(G), \alpha^*(G)).$$
-/
@[category research open, AMS 5]
theorem merino_welsh_conjecture :
    ∀ {V : Type} [Fintype V] (G : SimpleGraph V),
      G.Connected → (∀ e ∈ G.edgeSet, ¬ G.IsBridge e) →
      spanningTrees G ≤ max (acyclicOrientations G) (totallyCyclicOrientations G) := by
  sorry

/-- Every finite simple graph admits at least one acyclic orientation (obtained by orienting
edges strictly upward along a linear ordering of the vertices). -/
@[category test, AMS 5]
theorem exists_acyclic_orientation [Fintype V] (G : SimpleGraph V) :
    ∃ o : Orientation G, o.IsAcyclic := by
  let e : V ≃ Fin (Fintype.card V) := Fintype.equivFin V
  refine ⟨⟨fun u v => G.Adj u v ∧ e u < e v,
    fun h => h.1,
    fun h1 h2 => lt_asymm h1.2 h2.2,
    fun h => ?_⟩, ?_⟩
  · have hne : e _ ≠ e _ := fun heq => G.ne_of_adj h (e.injective heq)
    rcases lt_or_gt_of_ne hne with hlt | hgt
    · exact Or.inl ⟨h, hlt⟩
    · exact Or.inr ⟨h.symm, hgt⟩
  · intro v hcycle
    have hlt : ∀ {x y : V}, Relation.TransGen (fun u w => G.Adj u w ∧ e u < e w) x y →
        e x < e y := by
      intro x y h
      induction h with
      | single hxy => exact hxy.2
      | tail _ hbc ih => exact lt_trans ih hbc.2
    exact lt_irrefl _ (hlt hcycle)

/-- If a graph has at least one edge, no orientation can be both acyclic and totally cyclic. -/
@[category test, AMS 5]
theorem not_isAcyclic_and_isTotallyCyclic_of_adj {G : SimpleGraph V} {u v : V}
    (hadj : G.Adj u v) (o : Orientation G) :
    ¬ (o.IsAcyclic ∧ o.IsTotallyCyclic) := by
  rintro ⟨hacyc, hcyc⟩
  rcases o.total hadj with huv | hvu
  · exact hacyc u (Relation.TransGen.head huv (hcyc u v huv))
  · exact hacyc v (Relation.TransGen.head hvu (hcyc v u hvu))

/-- Every finite simple graph has at least one acyclic orientation, so `acyclicOrientations G ≥ 1`. -/
@[category API, AMS 5]
theorem one_le_acyclicOrientations [Fintype V] (G : SimpleGraph V) :
    1 ≤ acyclicOrientations G := by
  have : Finite (Orientation G) :=
    Finite.of_injective (fun o : Orientation G => o.dir) (fun _ _ h => Orientation.ext h)
  obtain ⟨o, ho⟩ := exists_acyclic_orientation G
  have : Nonempty { o : Orientation G // o.IsAcyclic } := ⟨⟨o, ho⟩⟩
  exact Nat.card_pos

/-- The Merino–Welsh inequality holds for the one-vertex graph. -/
@[category test, AMS 5]
theorem merino_welsh_unique [Unique V] (G : SimpleGraph V) :
    spanningTrees G ≤ max (acyclicOrientations G) (totallyCyclicOrientations G) := by
  have hsub : Subsingleton { T : G.Subgraph // T.IsSpanning ∧ T.coe.IsTree } := by
    refine ⟨fun ⟨T₁, hS₁, _⟩ ⟨T₂, hS₂, _⟩ => Subtype.ext ?_⟩
    ext v w
    · exact ⟨fun _ => hS₂ v, fun _ => hS₁ v⟩
    · exact ⟨fun h => absurd (Subsingleton.elim v w) (G.ne_of_adj (T₁.adj_sub h)),
        fun h => absurd (Subsingleton.elim v w) (G.ne_of_adj (T₂.adj_sub h))⟩
  have h1 : spanningTrees G ≤ 1 := by
    by_cases hne : Nonempty { T : G.Subgraph // T.IsSpanning ∧ T.coe.IsTree }
    · have : Unique { T : G.Subgraph // T.IsSpanning ∧ T.coe.IsTree } :=
        uniqueOfSubsingleton (Classical.arbitrary _)
      exact le_of_eq Nat.card_unique
    · have : IsEmpty { T : G.Subgraph // T.IsSpanning ∧ T.coe.IsTree } :=
        not_nonempty_iff.mp hne
      simp [spanningTrees]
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
