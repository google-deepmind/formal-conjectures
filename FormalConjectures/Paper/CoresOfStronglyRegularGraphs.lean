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
# Cores of strongly regular graphs

*References:*
* [Open Problem Garden, Cores of strongly regular graphs]
  (http://www.openproblemgarden.org/op/cores_of_strongly_regular_graphs)
* [CK08] Cameron, P. J. and Kazanidis, P. A. (2008). "Cores of symmetric graphs."
  *J. Aust. Math. Soc.* 85, pp. 145--154.
-/

@[expose] public section

open SimpleGraph

namespace CoresOfStronglyRegularGraphs

variable {V : Type*}

/-- A graph is a **core** if every homomorphism from the graph to itself is bijective. -/
def IsCore (G : SimpleGraph V) : Prop :=
  ∀ f : G →g G, Function.Bijective f

/-- $G$ is **strongly regular** if it is strongly regular for some parameters. -/
def IsStronglyRegular [Fintype V] [DecidableEq V] (G : SimpleGraph V)
    [DecidableRel G.Adj] : Prop :=
  ∃ n k ℓ μ : ℕ, G.IsSRGWith n k ℓ μ

/-- The induced subgraph of $G$ on $s$ is a **complete core of $G$** if it is a complete graph,
it is a core, and there is a homomorphism from $G$ to it. -/
def HasCompleteCore (G : SimpleGraph V) : Prop :=
  ∃ s : Set V, IsCore (G.induce s) ∧ Nonempty (G →g G.induce s) ∧
    ∀ x y : s, x ≠ y → G.Adj x y

/--
**Cores of strongly regular graphs** (Cameron--Kazanidis).

Does every strongly regular graph have a core that is either the graph itself or a complete
graph?

The answer is known to be yes for rank-$3$ graphs, for several geometric families, and for all
strongly regular graphs on at most $36$ vertices.
-/
@[category research open, question, AMS 5]
theorem cores_of_strongly_regular_graphs :
    ∀ (V : Type) [Fintype V] [DecidableEq V] (G : SimpleGraph V) [DecidableRel G.Adj],
      IsStronglyRegular G →
      IsCore G ∨ HasCompleteCore G := by
  sorry

/-- Every homomorphism from a complete graph to itself is injective, since adjacent vertices
must map to adjacent, hence distinct, vertices. -/
@[category test, AMS 5]
theorem isCore_completeGraph (n : ℕ) : IsCore (completeGraph (Fin n)) := by
  intro f
  have hinj : Function.Injective f := by
    intro x y hxy
    by_contra hne
    have hadj : (completeGraph (Fin n)).Adj x y := hne
    have := f.map_adj hadj
    rw [hxy] at this
    exact this.ne rfl
  exact ⟨hinj, Finite.surjective_of_injective hinj⟩

/-- The complete graph $K_3$ is strongly regular. -/
@[category test, AMS 5]
theorem isStronglyRegular_completeGraph_three :
    IsStronglyRegular (completeGraph (Fin 3)) :=
  ⟨3, 2, 1, 0,
    { card := rfl
      regular := fun v ↦ by revert v; decide
      of_adj := by decide
      of_not_adj := by unfold Pairwise; decide }⟩

/-- The $5$-cycle is strongly regular with parameters $(5, 2, 0, 1)$. -/
@[category test, AMS 5]
theorem isStronglyRegular_cycleGraph_five : IsStronglyRegular (cycleGraph 5) :=
  ⟨5, 2, 0, 1,
    { card := rfl
      regular := fun v ↦ by revert v; decide
      of_adj := by decide
      of_not_adj := by unfold Pairwise; decide }⟩

end CoresOfStronglyRegularGraphs
