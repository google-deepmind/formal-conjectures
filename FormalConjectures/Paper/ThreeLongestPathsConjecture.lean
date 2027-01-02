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
# The Three Longest Paths Conjecture

*References:*
- [Ga68] T. Gallai, Problem 4, in *Theory of Graphs* (Proc. Colloq., Tihany, 1966),
  Academic Press, New York, 1968, p. 362.
- [Wa69] H. Walther, *Über die Nichtexistenz eines Knotenpunktes, durch den alle längsten
  Wege eines Graphen gehen*, Journal of Combinatorial Theory 6 (1969), 1–6.
- [Za76] T. Zamfirescu, *On longest paths and circuits in graphs*, Mathematica Scandinavica
  38 (1976), 211–239.
- [Ax09] M. Axenovich, *When do three longest paths have a common vertex?*, Discrete
  Mathematics, Algorithms and Applications 1 (2009), 115–120 [PDF](https://wwwalt.math.kit.edu/iag6/~axenovich/media/path-trans.pdf).
- [CFGL17] G. Chen, J. Faudree, R. J. Gould, M. S. Jacobson, and L. Lesniak, *Intersecting
  longest paths*, Discussiones Mathematicae Graph Theory 37 (2017), 309–317.

In 1966, Tibor Gallai [Ga68] asked whether all longest paths in a finite connected graph
share a common vertex. Walther [Wa69] disproved this with a 25-vertex counterexample, and
Walther–Voss (1974) and Zamfirescu [Za76] reduced the counterexample to 12 vertices.

While any *two* longest paths in a connected graph always share a common vertex (recorded below
as `two_longest_paths_intersect`), Zamfirescu [Za76] asked whether any *three* longest paths
in a connected graph must have a common vertex. This remains a well-known open problem in
graph theory.
-/

@[expose] public section
namespace ThreeLongestPathsConjecture

open SimpleGraph

/-- A walk `p` in a simple graph `G` is a **longest path** if it is a path (no repeated
vertices) and its length is at least the length of every path in `G`. -/
def IsLongestPath {V : Type*} (G : SimpleGraph V) {u v : V} (p : G.Walk u v) : Prop :=
  p.IsPath ∧ ∀ (u' v' : V) (q : G.Walk u' v'), q.IsPath → q.length ≤ p.length

/--
**The Three Longest Paths Conjecture** [Za76], [Ax09, Conjecture 1]: In any finite connected simple graph, any
three longest paths share at least one common vertex.
-/
@[category research open, AMS 5]
theorem three_longest_paths_conjecture {V : Type*} [Fintype V]
    (G : SimpleGraph V) (hG : G.Connected)
    {u₁ v₁ u₂ v₂ u₃ v₃ : V}
    (p₁ : G.Walk u₁ v₁) (hp₁ : IsLongestPath G p₁)
    (p₂ : G.Walk u₂ v₂) (hp₂ : IsLongestPath G p₂)
    (p₃ : G.Walk u₃ v₃) (hp₃ : IsLongestPath G p₃) :
    ∃ w : V, w ∈ p₁.support ∧ w ∈ p₂.support ∧ w ∈ p₃.support := by
  sorry

/-- Any two longest paths in a simple graph have the same length. -/
@[category test, AMS 5]
theorem isLongestPath_length_eq {V : Type*} {G : SimpleGraph V}
    {u₁ v₁ u₂ v₂ : V} {p₁ : G.Walk u₁ v₁} {p₂ : G.Walk u₂ v₂}
    (hp₁ : IsLongestPath G p₁) (hp₂ : IsLongestPath G p₂) :
    p₁.length = p₂.length :=
  le_antisymm (hp₂.2 u₁ v₁ p₁ hp₁.1) (hp₁.2 u₂ v₂ p₂ hp₂.1)

/-- In a connected simple graph, any **two** longest paths share at least one common vertex. -/
@[category test, AMS 5]
theorem two_longest_paths_intersect {V : Type*} [DecidableEq V]
    (G : SimpleGraph V) (hG : G.Connected)
    {u₁ v₁ u₂ v₂ : V}
    (p₁ : G.Walk u₁ v₁) (hp₁ : IsLongestPath G p₁)
    (p₂ : G.Walk u₂ v₂) (hp₂ : IsLongestPath G p₂) :
    ∃ w : V, w ∈ p₁.support ∧ w ∈ p₂.support := by
  sorry

/-- Every longest path in a complete graph visits all vertices, so the conjecture holds for
complete graphs. -/
@[category test, AMS 5]
theorem three_longest_paths_complete {V : Type*} [Nonempty V]
    {u₁ v₁ u₂ v₂ u₃ v₃ : V}
    (p₁ : (⊤ : SimpleGraph V).Walk u₁ v₁) (hp₁ : IsLongestPath (⊤ : SimpleGraph V) p₁)
    (p₂ : (⊤ : SimpleGraph V).Walk u₂ v₂) (hp₂ : IsLongestPath (⊤ : SimpleGraph V) p₂)
    (p₃ : (⊤ : SimpleGraph V).Walk u₃ v₃) (hp₃ : IsLongestPath (⊤ : SimpleGraph V) p₃) :
    ∃ w : V, w ∈ p₁.support ∧ w ∈ p₂.support ∧ w ∈ p₃.support := by
  have hmem : ∀ {u v : V} (p : (⊤ : SimpleGraph V).Walk u v),
      IsLongestPath (⊤ : SimpleGraph V) p → ∀ w : V, w ∈ p.support := by
    intro u v p hp w
    by_contra hw
    have hvw : (⊤ : SimpleGraph V).Adj v w := by
      simp only [top_adj]
      intro h
      exact hw (h ▸ p.end_mem_support)
    have hpath : (p.concat hvw).IsPath := by
      rw [Walk.isPath_def, Walk.support_concat, List.nodup_append]
      refine ⟨hp.1.support_nodup, List.nodup_singleton w, ?_⟩
      intro x hx y hy hxy
      rw [List.mem_singleton.mp hy] at hxy
      exact hw (hxy ▸ hx)
    have hle := hp.2 u w (p.concat hvw) hpath
    rw [Walk.length_concat] at hle
    omega
  obtain ⟨w⟩ := ‹Nonempty V›
  exact ⟨w, hmem p₁ hp₁ w, hmem p₂ hp₂ w, hmem p₃ hp₃ w⟩

/-- In a star graph on `Option (Fin n)` (center `none`, leaves `some i`) with `n ≥ 1`,
every longest path passes through the center, so any three longest paths share `none`. -/
@[category test, AMS 5]
theorem three_longest_paths_star (n : ℕ) (hn : 0 < n) :
    let G : SimpleGraph (Option (Fin n)) := SimpleGraph.fromRel (fun a b => a = none ∧ b ≠ none)
    ∀ {u₁ v₁ u₂ v₂ u₃ v₃ : Option (Fin n)}
      (p₁ : G.Walk u₁ v₁) (_ : IsLongestPath G p₁)
      (p₂ : G.Walk u₂ v₂) (_ : IsLongestPath G p₂)
      (p₃ : G.Walk u₃ v₃) (_ : IsLongestPath G p₃),
      ∃ w : Option (Fin n), w ∈ p₁.support ∧ w ∈ p₂.support ∧ w ∈ p₃.support := by
  intro G u₁ v₁ u₂ v₂ u₃ v₃ p₁ hp₁ p₂ hp₂ p₃ hp₃
  have hadj0 : G.Adj none (some ⟨0, hn⟩) := by
    simp [G, SimpleGraph.fromRel_adj]
  have hcenter : ∀ {u v : Option (Fin n)} (p : G.Walk u v),
      IsLongestPath G p → none ∈ p.support := by
    intro u v p hp
    have hlen : 1 ≤ p.length := by
      have h1 := hp.2 none (some ⟨0, hn⟩) (Walk.cons hadj0 Walk.nil) (by simp)
      simpa using h1
    cases p with
    | nil => simp at hlen
    | @cons _ b _ hab rest =>
      have : u = none ∨ b = none := by
        simp only [G, SimpleGraph.fromRel_adj] at hab
        rcases hab.2 with ⟨rfl, _⟩ | ⟨rfl, _⟩
        · exact Or.inl rfl
        · exact Or.inr rfl
      rcases this with rfl | rfl
      · exact Walk.start_mem_support _
      · exact List.mem_cons_of_mem u (Walk.start_mem_support rest)
  exact ⟨none, hcenter p₁ hp₁, hcenter p₂ hp₂, hcenter p₃ hp₃⟩

end ThreeLongestPathsConjecture
