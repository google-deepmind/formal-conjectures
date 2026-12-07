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
# Strongly regular geodetic graphs

A graph is geodetic if any two vertices are joined by a unique shortest path. A connected,
non-complete strongly regular graph has diameter $2$. It is geodetic exactly when any two
non-adjacent vertices have exactly one common neighbour, that is, when $\mu = 1$.

The known strongly regular geodetic graphs are the $5$-cycle, the Petersen graph and the
Hoffman–Singleton graph. These are Moore graphs of diameter $2$. It is not known whether there
are infinitely many strongly regular geodetic graphs, or whether any of them is not a Moore graph
[BB88].

*References:*
- [Wikipedia](https://en.wikipedia.org/wiki/Geodetic_graph)
- [BB88] Blokhuis, A. and Brouwer, A. E., *Geodetic graphs of diameter two*.
  Geom. Dedicata 25 (1988), 527-533.
- [DF01] Deutsch, J. and Fisher, P. H., *On strongly regular graphs with $\mu = 1$*.
  European J. Combin. 22 (2001), 303-306.
-/

@[expose] public section

open SimpleGraph

namespace GeodeticGraph

variable {V : Type*}

/-- `G` is geodetic: any two connected vertices are joined by a unique shortest walk. -/
def IsGeodetic (G : SimpleGraph V) : Prop :=
  ∀ u v, G.Reachable u v → ∃! p : G.Walk u v, p.length = G.dist u v

/-- Sanity check: every complete graph is geodetic. -/
@[category test, AMS 5]
theorem isGeodetic_top : IsGeodetic (⊤ : SimpleGraph V) := by
  intro u v _
  by_cases h : u = v
  · subst h
    exact ⟨Walk.nil, by simp, fun p hp ↦ (Walk.length_eq_zero_iff.mp (by simpa using hp)).eq_nil⟩
  · have hd : (⊤ : SimpleGraph V).dist u v = 1 := by simpa using h
    refine ⟨Walk.cons (by simpa using h) Walk.nil, by simp [hd], fun p hp ↦ ?_⟩
    rw [hd] at hp
    cases p with
    | nil => exact absurd rfl h
    | cons h' q =>
      simp only [Walk.length_cons, add_eq_right] at hp
      obtain rfl := Walk.eq_of_length_eq_zero hp
      rw [(Walk.length_eq_zero_iff.mp hp).eq_nil]

/-- `G` is a strongly regular geodetic graph on `n` vertices: a connected, non-complete, strongly
regular graph that is geodetic. -/
def IsStronglyRegularGeodetic {n : ℕ} (G : SimpleGraph (Fin n)) [DecidableRel G.Adj] : Prop :=
  G.Connected ∧ G ≠ ⊤ ∧ (∃ k ℓ μ, G.IsSRGWith n k ℓ μ) ∧ IsGeodetic G

/--
Are there infinitely many strongly regular geodetic graphs? We ask whether infinitely many
numbers $n$ are the order of a strongly regular geodetic graph.
-/
@[category research open, question, AMS 5]
theorem strongly_regular_geodetic_infinite :
    {n : ℕ | ∃ (G : SimpleGraph (Fin n)) (_ : DecidableRel G.Adj),
      IsStronglyRegularGeodetic G}.Infinite := by
  sorry

/--
Is there a strongly regular geodetic graph that is not a Moore graph? A strongly regular geodetic
graph is a Moore graph exactly when it has no triangle, so we ask for one with a triangle.
-/
@[category research open, question, AMS 5]
theorem strongly_regular_geodetic_not_moore :
    ∃ (n : ℕ) (G : SimpleGraph (Fin n)) (_ : DecidableRel G.Adj),
      IsStronglyRegularGeodetic G ∧ ¬ G.CliqueFree 3 := by
  sorry

end GeodeticGraph
