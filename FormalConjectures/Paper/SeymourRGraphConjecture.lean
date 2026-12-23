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
# Seymour's generalized Berge–Fulkerson conjecture for $r$-graphs (1979)

An $r$-graph is an $r$-regular loopless multigraph in which every odd set of vertices is joined
to its complement by at least $r$ edges. Seymour conjectured that every $r$-graph has $2r$
perfect matchings such that every edge lies in exactly two of them (see also Conjecture 1.5 of
Ma–Steffen–Wolf–Zhang [MSWZ24] for the positive-$r$ formulation).

For $r = 3$, every bridgeless cubic graph is a $3$-graph, and the statement generalizes the
Berge–Fulkerson conjecture for simple cubic graphs formalized in
`FormalConjectures/Wikipedia/BergeFulkersonConjecture.lean` to loopless multigraphs. The
general conjecture remains open.

*References:*
* P. D. Seymour, *On multi-colourings of cubic graphs, and conjectures of Fulkerson and
  Tutte*, Proc. London Math. Soc. (3) **38** (1979), 423–460.
* [MSWZ24] Y. Ma, E. Steffen, I. Wolf, and X. Zhang, *Conjectures on $r$-graphs and edge
  colorings*, Conjecture 1.5, [arXiv:2411.01753](https://arxiv.org/html/2411.01753v2#S1).
* [Berge–Fulkerson conjecture](https://en.wikipedia.org/wiki/Fulkerson_conjecture)
-/

@[expose] public section

open Finset

namespace SeymourRGraphConjecture

variable {V E : Type*} [Fintype V] [Fintype E]

/-- `G` is an `r`-graph if it is a finite loopless multigraph on full vertex and edge types `V`
and `E` that is `r`-regular and in which every odd vertex set has cut size at least `r`. -/
def IsRGraph (G : Graph V E) (r : ℕ) : Prop :=
  G.IsFullLoopless ∧ (∀ v, G.degree v = r) ∧
    ∀ X : Finset V, Odd X.card → r ≤ (G.cutEdges X).card

open scoped Classical in
/-- `G` has `k` perfect matchings covering every edge exactly twice. -/
def HasDoubleMatchingCover (G : Graph V E) (k : ℕ) : Prop :=
  ∃ M : Fin k → Finset E,
    (∀ i, G.IsPerfectMatching (M i)) ∧
      ∀ e : E, (univ.filter fun i => e ∈ M i).card = 2

/--
**Seymour's generalized Berge–Fulkerson conjecture (1979).**

Every $r$-graph has $2r$ perfect matchings such that every edge lies in exactly two of them.
See also `FormalConjectures/Wikipedia/BergeFulkersonConjecture.lean` for the $r = 3$ simple
cubic graph case.
-/
@[category research open, AMS 5]
theorem seymour_generalized_berge_fulkerson_conjecture :
    ∀ {V E : Type} [Fintype V] [DecidableEq V] [Fintype E] [DecidableEq E]
      (G : Graph V E) (r : ℕ), IsRGraph G r → HasDoubleMatchingCover G (2 * r) := by
  sorry

/-- For $r \ge 1$, every $r$-graph has an even number of vertices. -/
@[category test, AMS 5]
theorem isRGraph_even_card {G : Graph V E} {r : ℕ} (hr : 1 ≤ r) (hG : IsRGraph G r) :
    Even (Fintype.card V) := by
  classical
  rw [← Nat.not_odd_iff_even]
  intro hodd
  have hcut : r ≤ (G.cutEdges univ).card := hG.2.2 univ (by simpa using hodd)
  have hempty : G.cutEdges univ = ∅ := by
    ext e
    simp only [Graph.cutEdges, Graph.IsCutEdge, mem_filter, mem_univ, true_and, notMem_empty,
      iff_false]
    rintro ⟨_, v, hv, _⟩
    exact hv trivial
  simp [hempty] at hcut
  omega

/-- The loopless multigraph with two vertices and `r` parallel edges. -/
def twoVertex (r : ℕ) : Graph (Fin 2) (Fin r) where
  vertexSet := Set.univ
  edgeSet := Set.univ
  IsLink _ x y := (x = 0 ∧ y = 1) ∨ (x = 1 ∧ y = 0)
  isLink_symm := fun _ _ => ⟨by
    rintro _ _ (⟨rfl, rfl⟩ | ⟨rfl, rfl⟩)
    · exact Or.inr ⟨rfl, rfl⟩
    · exact Or.inl ⟨rfl, rfl⟩⟩
  eq_or_eq_of_isLink_of_isLink := by
    rintro _ _ _ _ _ (⟨rfl, rfl⟩ | ⟨rfl, rfl⟩) (⟨rfl, rfl⟩ | ⟨rfl, rfl⟩) <;> simp
  edge_mem_iff_exists_isLink := by
    intro e
    simp only [Set.mem_univ, true_iff]
    exact ⟨0, 1, Or.inl ⟨rfl, rfl⟩⟩
  left_mem_of_isLink := by intro _ _ _ _; trivial

/-- Every vertex of `twoVertex r` is incident with every edge. -/
@[category API, AMS 5]
lemma twoVertex_inc (r : ℕ) (e : Fin r) (v : Fin 2) : (twoVertex r).Inc e v := by
  fin_cases v
  · exact ⟨1, Or.inl ⟨rfl, rfl⟩⟩
  · exact ⟨0, Or.inr ⟨rfl, rfl⟩⟩

/-- The two-vertex multigraph with `r` parallel edges is an `r`-graph. -/
@[category test, AMS 5]
theorem twoVertex_isRGraph (r : ℕ) : IsRGraph (twoVertex r) r := by
  classical
  refine ⟨⟨rfl, rfl, ?_⟩, ?_, ?_⟩
  · intro e x hx
    fin_cases x <;> simp [Graph.IsLoopAt, twoVertex] at hx
  · intro v
    simp [Graph.degree, twoVertex_inc]
  · intro X hodd
    have hcard : X.card = 1 := by
      have hle : X.card ≤ 2 := by simpa using card_le_univ X
      have hpos : 0 < X.card := Odd.pos hodd
      have hne : X.card ≠ 2 := fun h => (Nat.not_even_iff_odd.mpr hodd) (by simp [h])
      omega
    obtain ⟨v, rfl⟩ := card_eq_one.mp hcard
    have hcut : (twoVertex r).cutEdges {v} = univ := by
      apply eq_univ_of_forall
      intro e
      refine mem_filter.mpr ⟨mem_univ e, ⟨v, mem_singleton_self v, twoVertex_inc r e v⟩, ?_⟩
      fin_cases v
      · exact ⟨1, by simp, twoVertex_inc r e 1⟩
      · exact ⟨0, by simp, twoVertex_inc r e 0⟩
    simp [hcut]

/-- The two-vertex `r`-graph has a double cover by `2r` perfect matchings. -/
@[category test, AMS 5]
theorem two_vertex_rGraph_double_cover (r : ℕ) :
    IsRGraph (twoVertex r) r ∧ HasDoubleMatchingCover (twoVertex r) (2 * r) := by
  refine ⟨twoVertex_isRGraph r, ?_⟩
  sorry

end SeymourRGraphConjecture
