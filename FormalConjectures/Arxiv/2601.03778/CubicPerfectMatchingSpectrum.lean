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
# Perfect matchings of cubic graphs and the adjacency spectrum

Two graphs are cospectral if their adjacency matrices have the same characteristic polynomial.
Pairs of cospectral regular graphs are known where one graph has a perfect matching and the other
does not, so the existence of a perfect matching is not determined by the spectrum of a regular
graph. None of these examples are cubic. Haemers asks whether the existence of a perfect matching
in a cubic graph can be seen from its spectrum, and shows that the analogous statement for three
edge-disjoint perfect matchings (a proper `3`-edge-colouring) fails for infinitely many pairs.

*Reference:* [arxiv/2601.03778](https://arxiv.org/abs/2601.03778)
**On perfect matchings, edge-colourings and eigenvalues of cubic graphs**
by *Willem H. Haemers*
-/

@[expose] public section

namespace Arxiv.«2601.03778»

variable {V : Type*}

/-- Two graphs on the same finite vertex type are cospectral if their adjacency matrices have the
same characteristic polynomial. -/
def Cospectral [Fintype V] [DecidableEq V] (G H : SimpleGraph V)
    [DecidableRel G.Adj] [DecidableRel H.Adj] : Prop :=
  (G.adjMatrix ℤ).charpoly = (H.adjMatrix ℤ).charpoly

/-- The graph `G` has a perfect matching: a set of edges that meets every vertex exactly once. -/
def HasPerfectMatching (G : SimpleGraph V) : Prop :=
  ∃ M : Set (Sym2 V), M ⊆ G.edgeSet ∧ ∀ v : V, ∃! e, e ∈ M ∧ v ∈ e

open Classical in
/-- **Question of Haemers.** If two cospectral cubic graphs are given, does one have a perfect
matching exactly when the other has one? -/
@[category research open, question, AMS 5]
theorem cospectral_cubic_perfect_matching (n : ℕ) (G H : SimpleGraph (Fin n))
    (hG : G.IsRegularOfDegree 3) (hH : H.IsRegularOfDegree 3) (hGH : Cospectral G H) :
    HasPerfectMatching G ↔ HasPerfectMatching H := by
  sorry

end Arxiv.«2601.03778»
