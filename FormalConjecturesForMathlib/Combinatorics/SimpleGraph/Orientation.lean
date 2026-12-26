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

public import Mathlib.Combinatorics.SimpleGraph.Basic
public import Mathlib.Data.Fintype.Card
public import Mathlib.Logic.Relation
public import Mathlib.SetTheory.Cardinal.Finite

@[expose] public section

/-!
# Orientations of simple graphs

This file defines orientations of a `SimpleGraph`, acyclic and totally cyclic orientations,
and the counts `SimpleGraph.acyclicOrientations` and `SimpleGraph.totallyCyclicOrientations`.
-/

namespace SimpleGraph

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

/-- The number of acyclic orientations of `G`. For a finite simple graph `G`, this equals the
Tutte evaluation $T_G(2, 0)$. -/
noncomputable def acyclicOrientations (G : SimpleGraph V) : ℕ :=
  Nat.card { o : Orientation G // o.IsAcyclic }

/-- The number of totally cyclic orientations of `G`. For a finite simple graph `G`, this equals
the Tutte evaluation $T_G(0, 2)$. -/
noncomputable def totallyCyclicOrientations (G : SimpleGraph V) : ℕ :=
  Nat.card { o : Orientation G // o.IsTotallyCyclic }

/-- Every finite simple graph admits at least one acyclic orientation (obtained by orienting
edges strictly upward along a linear ordering of the vertices). -/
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
theorem not_isAcyclic_and_isTotallyCyclic_of_adj {G : SimpleGraph V} {u v : V}
    (hadj : G.Adj u v) (o : Orientation G) :
    ¬ (o.IsAcyclic ∧ o.IsTotallyCyclic) := by
  rintro ⟨hacyc, hcyc⟩
  rcases o.total hadj with huv | hvu
  · exact hacyc u (Relation.TransGen.head huv (hcyc u v huv))
  · exact hacyc v (Relation.TransGen.head hvu (hcyc v u hvu))

/-- Every finite simple graph has at least one acyclic orientation, so
`1 ≤ acyclicOrientations G`. -/
theorem one_le_acyclicOrientations [Fintype V] (G : SimpleGraph V) :
    1 ≤ acyclicOrientations G := by
  have : Finite (Orientation G) :=
    Finite.of_injective (fun o : Orientation G => o.dir) (fun _ _ h => Orientation.ext h)
  obtain ⟨o, ho⟩ := exists_acyclic_orientation G
  have : Nonempty { o : Orientation G // o.IsAcyclic } := ⟨⟨o, ho⟩⟩
  exact Nat.card_pos

end SimpleGraph
