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
# Stanley's switching reconstruction conjecture

To *switch* a vertex $v$ of a simple graph is to exchange the neighbours and non-neighbours of
$v$: every edge incident with $v$ is deleted, and every non-edge incident with $v$ is added. The
*switching deck* of a graph is the multiset of isomorphism types of the graphs obtained by
switching at each of its vertices. A graph is *switching-reconstructible* if every graph with the
same switching deck is isomorphic to it.

Stanley asked in 1985 whether every graph on at least five vertices is switching-reconstructible.
The bound is sharp: there are non-isomorphic graphs on four vertices with the same switching
deck, for instance the empty graph on four vertices and the $4$-cycle. Stanley proved that
graphs whose number of vertices is not divisible by $4$ are switching-reconstructible, and the
conjecture is known for several classes, including disconnected, regular and triangle-free
graphs, and for graphs on fewer than $16$ vertices.

*References:*
* [Open Problem Garden] *Switching reconstruction conjecture*.
  [openproblemgarden.org](https://www.openproblemgarden.org/op/switching_reconstruction_conjecture)
* [St85] Stanley, R. P. (1985). "Reconstruction from vertex-switching." *J. Combin. Theory
  Ser. B* 38, pp. 132--138.
* [CDS26] Cavaleri, M., Donno, A. and Spessato, S. (2026). "Switching reconstruction of signed
  graphs: net-degree and balance."
  [arXiv:2611.13901](https://arxiv.org/abs/2611.13901)
-/

@[expose] public section

open SimpleGraph

namespace SwitchingReconstructionConjecture

/-- The graph obtained from `G` by **switching** at the vertex `v`: the vertex `v` becomes
adjacent exactly to those other vertices to which it was not adjacent in `G`, and all other
adjacencies are unchanged. -/
def switch {V : Type*} (G : SimpleGraph V) (v : V) : SimpleGraph V where
  Adj x y := x ≠ y ∧ ( ((x = v ∨ y = v) ∧ ¬ G.Adj x y) ∨ (¬ (x = v ∨ y = v) ∧ G.Adj x y))
  symm := ⟨fun x y h => by
    refine ⟨h.1.symm, ?_⟩
    rcases h.2 with ⟨hv, hn⟩ | ⟨hv, ha⟩
    · exact Or.inl ⟨hv.symm, fun hyx => hn (G.adj_symm hyx)⟩
    · exact Or.inr ⟨fun h' => hv h'.symm, G.adj_symm ha⟩⟩
  loopless := ⟨fun x h => h.1 rfl⟩

/-- Two graphs are **switching-hypomorphic** if there is a bijection `σ` between their vertex
sets such that the graph obtained from `G` by switching at `v` is isomorphic to the graph
obtained from `H` by switching at `σ v`, for every vertex `v`; i.e. `G` and `H` have the same
switching deck. -/
def SwitchingHypomorphic {V W : Type*} (G : SimpleGraph V) (H : SimpleGraph W) : Prop :=
  ∃ σ : V ≃ W, ∀ v : V, Nonempty (switch G v ≃g switch H (σ v))

/--
**Stanley's switching reconstruction conjecture (1985).**

Every finite simple graph on at least five vertices is switching-reconstructible: any two
switching-hypomorphic graphs on at least five vertices are isomorphic.
-/
@[category research open, AMS 5]
theorem switching_reconstruction_conjecture {V W : Type} [Fintype V] [Fintype W]
    (hV : 5 ≤ Fintype.card V) (G : SimpleGraph V) (H : SimpleGraph W)
    (h : SwitchingHypomorphic G H) : Nonempty (G ≃g H) := by
  sorry

instance {V : Type*} [DecidableEq V] (G : SimpleGraph V) [DecidableRel G.Adj] (v : V) :
    DecidableRel (switch G v).Adj :=
  fun x y => inferInstanceAs (Decidable (x ≠ y ∧
    (((x = v ∨ y = v) ∧ ¬ G.Adj x y) ∨ (¬ (x = v ∨ y = v) ∧ G.Adj x y))))

/-- The graph obtained by switching the empty graph on four vertices at the vertex $0$: the
vertex $0$ is adjacent to $1$, $2$ and $3$, and there are no other edges. -/
def switchedBot : SimpleGraph (Fin 4) where
  Adj x y := x ≠ y ∧ (x = 0 ∨ y = 0)
  symm := ⟨fun _ _ h => ⟨h.1.symm, h.2.symm⟩⟩
  loopless := ⟨fun _ h => h.1 rfl⟩

instance : DecidableRel switchedBot.Adj := fun x y =>
  inferInstanceAs (Decidable (x ≠ y ∧ (x = 0 ∨ y = 0)))

/-- API lemma: two graphs on `Fin 4` are isomorphic if some permutation of the vertices preserves
adjacency in both directions. -/
@[category API, AMS 5]
lemma nonempty_iso_of_perm (G H : SimpleGraph (Fin 4))
    (h : ∃ e : Equiv.Perm (Fin 4), ∀ x y, G.Adj x y ↔ H.Adj (e x) (e y)) :
    Nonempty (G ≃g H) := by
  obtain ⟨e, he⟩ := h
  exact ⟨⟨e, fun {a b} => (he a b).symm⟩⟩

/-- Switching the empty graph on four vertices at any vertex gives a star $K_{1,3}$. -/
@[category test, AMS 5]
theorem switch_bot_fin_four (v : Fin 4) :
    Nonempty (switch (⊥ : SimpleGraph (Fin 4)) v ≃g switchedBot) := by
  apply nonempty_iso_of_perm
  revert v
  decide

/-- Switching the $4$-cycle at any vertex gives a star $K_{1,3}$. -/
@[category test, AMS 5]
theorem switch_cycleGraph_four (v : Fin 4) :
    Nonempty (switch (cycleGraph 4) v ≃g switchedBot) := by
  apply nonempty_iso_of_perm
  revert v
  decide

/-- The empty graph and the $4$-cycle on four vertices are not isomorphic, since the $4$-cycle
has edges. -/
@[category test, AMS 5]
theorem bot_not_iso_cycleGraph_four : ¬ Nonempty ((⊥ : SimpleGraph (Fin 4)) ≃g cycleGraph 4) := by
  rintro ⟨e⟩
  have h : (cycleGraph 4).Adj 0 1 := by decide
  have := e.symm.map_adj_iff.mpr h
  exact this

end SwitchingReconstructionConjecture
