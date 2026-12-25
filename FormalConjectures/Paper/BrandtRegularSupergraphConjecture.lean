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
# Brandt's regular supergraph conjecture

A *maximal triangle-free* graph is a triangle-free graph to which no edge can be added without
creating a triangle. A *vertex multiplication* expands a vertex into an independent set whose
members have exactly the same neighbours as the original vertex; a graph obtained from $G$ by
vertex multiplications is a *blow-up* of $G$.

Brandt conjectured in 2002 that every maximal triangle-free graph $G$ with minimum degree at
least $n(G)/3$ has a regular supergraph obtained from $G$ by vertex multiplications. An
affirmative answer implies that every triangle-free graph with minimum degree greater than
$n/3$ is $4$-colourable.

*References:*
* [West] D. B. West, *Open problems: regular supergraphs of maximal triangle-free graphs*.
  [dwest.web.illinois.edu](https://dwest.web.illinois.edu/openp/regsup.html)
* [Br02] Brandt, S. (2002). "A 4-colour problem for dense triangle-free graphs."
  *Discrete Math.* 251(1--3), pp. 33--46.
* [ŁNP24] Łuczak, T., Polcyn, J. and Reiher, C. (2024). "Strong Brandt--Thomassé theorems."
  [arXiv:2406.10745](https://arxiv.org/abs/2406.10745)
-/

@[expose] public section

open SimpleGraph

namespace BrandtRegularSupergraphConjecture

/--
`H` is a **blow-up** of `G` (obtained from `G` by vertex multiplications) if there is a
surjection `f` from the vertices of `H` to the vertices of `G` such that two vertices of `H`
are adjacent exactly when their images are adjacent in `G`.
-/
def IsBlowup {W V : Type*} (H : SimpleGraph W) (G : SimpleGraph V) : Prop :=
  ∃ f : W → V, Function.Surjective f ∧ ∀ x y, H.Adj x y ↔ G.Adj (f x) (f y)

/--
**Brandt's regular supergraph conjecture (Brandt, 2002).**

Let `G` be a maximal triangle-free graph on `n` vertices with minimum degree at least `n / 3`.
Then some blow-up of `G` is regular.
-/
@[category research open, AMS 5]
theorem brandt_regular_supergraph_conjecture :
    ∀ {V : Type} [Fintype V] [DecidableEq V] (G : SimpleGraph V) [DecidableRel G.Adj],
      G.CliqueFree 3 →
      (∀ u v, u ≠ v → ¬ G.Adj u v → ∃ w, G.Adj u w ∧ G.Adj v w) →
      Fintype.card V ≤ 3 * G.minDegree →
      ∃ (m : ℕ) (H : SimpleGraph (Fin m)) (_ : DecidableRel H.Adj) (d : ℕ), IsBlowup H G ∧ H.IsRegularOfDegree d := by
  sorry

/-- Every graph is a blow-up of itself, via the identity map. -/
@[category test, AMS 5]
theorem isBlowup_self {V : Type*} (G : SimpleGraph V) : IsBlowup G G :=
  ⟨id, Function.surjective_id, fun _ _ => Iff.rfl⟩

/-- The $5$-cycle is triangle-free. -/
@[category test, AMS 5]
theorem cycleGraph_five_cliqueFree : (cycleGraph 5).CliqueFree 3 := by
  intro t ht
  obtain ⟨hcl, hcard⟩ := is3Clique_iff.mp ht
  revert hcl hcard
  revert t
  decide

/-- The $5$-cycle is maximal triangle-free: any two non-adjacent distinct vertices have a common
neighbour. -/
@[category test, AMS 5]
theorem cycleGraph_five_maximal :
    ∀ u v : Fin 5, u ≠ v → ¬ (cycleGraph 5).Adj u v →
      ∃ w, (cycleGraph 5).Adj u w ∧ (cycleGraph 5).Adj v w := by
  decide

end BrandtRegularSupergraphConjecture
