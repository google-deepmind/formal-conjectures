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
# The weak pentagon problem

Šámal conjectured that the edges of every triangle-free cubic graph can be coloured with five
colours so that the complement of each colour class is bipartite. Equivalently, every such graph
has a homomorphism to the Clebsch graph. This is a weaker version of Nešetřil's pentagon problem:
a homomorphism to $C_5$ gives such a colouring. DeVos and Šámal [DS11] proved the conclusion for
graphs of maximum degree at most $3$ and girth at least $17$.

*References:*
* [Open Problem Garden](https://www.openproblemgarden.org/op/weak_pentagon_problem)
* [DS11] DeVos, M., Šámal, R. (2011). "High-girth cubic graphs are homomorphic to the Clebsch
  graph." *J. Graph Theory* 66, pp. 241--259.
  [arXiv:math/0602580](https://arxiv.org/abs/math/0602580)
-/

@[expose] public section

open SimpleGraph

namespace WeakPentagonProblem

variable {V : Type*}

/-- The edges of `G` have a colouring with five colours such that, for each colour, the edges of
the other four colours form a bipartite graph. The colouring need not be proper. -/
def HasCutComplementColoring (G : SimpleGraph V) : Prop :=
  ∃ c : Sym2 V → Fin 5, ∀ i, (G.deleteEdges {e | c e = i}).IsBipartite

/--
**The weak pentagon problem.** The edges of every triangle-free cubic graph can be coloured with
five colours so that the complement of every colour class is a bipartite graph.
-/
@[category research open, AMS 5]
theorem weak_pentagon_problem (V : Type) [Fintype V] (G : SimpleGraph V) [DecidableRel G.Adj]
    (hG : G.IsRegularOfDegree 3) (hT : G.CliqueFree 3) : HasCutComplementColoring G := by
  sorry

/-- The **Clebsch graph** on $16$ vertices: the vertices of the $4$-dimensional cube, where two
vertices are adjacent if they differ in exactly one coordinate or in all four coordinates. -/
def clebschGraph : SimpleGraph (Fin 4 → Bool) where
  Adj x y := hammingDist x y = 1 ∨ hammingDist x y = 4
  symm := ⟨fun x y h => by rwa [hammingDist_comm y x]⟩
  loopless := ⟨fun x h => by simp at h⟩

instance : DecidableRel clebschGraph.Adj := fun x y =>
  inferInstanceAs (Decidable (hammingDist x y = 1 ∨ hammingDist x y = 4))

/-- The Clebsch graph is $5$-regular. -/
@[category test, AMS 5]
theorem clebschGraph_isRegularOfDegree : clebschGraph.IsRegularOfDegree 5 := by
  unfold SimpleGraph.IsRegularOfDegree
  decide +kernel

/-- The Clebsch graph has no triangle. -/
@[category test, AMS 5]
theorem clebschGraph_cliqueFree : clebschGraph.CliqueFree 3 := by
  have h : ∀ x y z, clebschGraph.Adj x y → clebschGraph.Adj x z → ¬ clebschGraph.Adj y z := by
    decide +kernel
  intro s hs
  obtain ⟨x, y, z, hxy, hxz, hyz, -⟩ := is3Clique_iff.mp hs
  exact h x y z hxy hxz hyz

/-- The `i`-th of five cuts of the Clebsch graph, given as a two-colouring of its vertices. Each
edge lies in exactly four of the five cuts. -/
def side (i : Fin 5) (x : Fin 4 → Bool) : Bool :=
  (x 0 ^^ x 1 ^^ x 2 ^^ x 3) ^^ if h : (i : ℕ) < 4 then x ⟨i, h⟩ else false

/-- The vertex of the Clebsch graph determined by its sides in the five cuts. -/
def ofSides (s : Fin 5 → Bool) : Fin 4 → Bool :=
  fun j => (s 0 ^^ s 1 ^^ s 2 ^^ s 3) ^^ s j.castSucc

/-- A graph has a colouring as in the weak pentagon problem if and only if it has a homomorphism
to the Clebsch graph. -/
@[category API, AMS 5]
theorem hasCutComplementColoring_iff (G : SimpleGraph V) :
    HasCutComplementColoring G ↔ Nonempty (G →g clebschGraph) := by
  constructor
  · rintro ⟨c, hc⟩
    let b : Fin 5 → V → Bool := fun i v => decide ((hc i).some v = 0)
    have hb : ∀ i u v, G.Adj u v → c s(u, v) ≠ i → b i u ≠ b i v := by
      intro i u v h hi
      have key : ∀ x y : Fin 2, x ≠ y → decide (x = 0) ≠ decide (y = 0) := by decide
      exact key _ _ ((hc i).some.valid (deleteEdges_adj.mpr ⟨h, hi⟩))
    have key : ∀ i : Fin 5, ∀ s t : Fin 5 → Bool, (∀ j, i ≠ j → s j ≠ t j) →
        clebschGraph.Adj (ofSides s) (ofSides t) := by
      decide +kernel
    exact ⟨⟨fun v => ofSides fun i => b i v, fun {u v} h =>
      key (c s(u, v)) _ _ fun j hj => hb j u v h hj⟩⟩
  · rintro ⟨f⟩
    have key : ∀ x y, clebschGraph.Adj x y → ∃ i, ∀ j, j ≠ i → side j x ≠ side j y := by
      decide +kernel
    have key' : ∀ e : Sym2 V, ∃ i, ∀ u v, e = s(u, v) → G.Adj u v →
        ∀ j, j ≠ i → side j (f u) ≠ side j (f v) := by
      intro e
      induction e with | _ u v
      by_cases h : G.Adj u v
      · obtain ⟨i, hi⟩ := key _ _ (f.map_adj h)
        refine ⟨i, fun a b hab _ j hj => ?_⟩
        rcases Sym2.eq_iff.mp hab with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
        exacts [hi j hj, (hi j hj).symm]
      · refine ⟨0, fun a b hab hadj => absurd ?_ h⟩
        rwa [← mem_edgeSet, hab]
    choose c hc using key'
    refine ⟨c, fun i => ?_⟩
    have C : (G.deleteEdges {e | c e = i}).Coloring Bool :=
      Coloring.mk (fun v => side i (f v)) fun {u v} h => by
        rw [deleteEdges_adj] at h
        exact hc _ u v rfl h.1 i fun hi => h.2 hi.symm
    simpa [SimpleGraph.IsBipartite] using C.colorable

/-- The equivalent form of the conjecture: every triangle-free cubic graph has a homomorphism to
the Clebsch graph. -/
@[category research open, AMS 5]
theorem weak_pentagon_problem.variants.clebsch (V : Type) [Fintype V] (G : SimpleGraph V)
    [DecidableRel G.Adj] (hG : G.IsRegularOfDegree 3) (hT : G.CliqueFree 3) :
    Nonempty (G →g clebschGraph) := by
  sorry

/-- A graph with a triangle has no such colouring, so the hypothesis `G.CliqueFree 3` is needed.
For example, the cubic graph $K_4$ has none. -/
@[category test, AMS 5]
theorem cliqueFree_of_hasCutComplementColoring {G : SimpleGraph V}
    (h : HasCutComplementColoring G) : G.CliqueFree 3 := by
  obtain ⟨f⟩ := (hasCutComplementColoring_iff G).mp h
  classical
  intro s hs
  obtain ⟨x, y, z, hxy, hxz, hyz, -⟩ := is3Clique_iff.mp hs
  exact clebschGraph_cliqueFree _
    (is3Clique_iff.mpr ⟨f x, f y, f z, f.map_adj hxy, f.map_adj hxz, f.map_adj hyz, rfl⟩)

end WeakPentagonProblem
