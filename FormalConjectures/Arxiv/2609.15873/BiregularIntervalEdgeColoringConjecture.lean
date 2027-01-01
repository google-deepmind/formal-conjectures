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
# The interval edge-coloring conjecture for biregular bipartite graphs

An *interval edge-coloring* of a graph is a proper edge-coloring by positive integers such that
the colors on the edges incident to any vertex form an interval of consecutive integers.

A bipartite graph is *$(a, b)$-biregular* if the vertices in one part all have degree $a$ and
the vertices in the other part all have degree $b$.

It is conjectured that every finite simple biregular bipartite graph has an interval edge-coloring
([CP26, §1](https://arxiv.org/html/2609.15873v1#S1)). This is
known when $a = 2$ and for $(3, 6)$-biregular graphs, but the conjecture is wide open in
general; the first unsolved case is $(3, 4)$.

*References:*
* [Wikipedia] *Interval edge coloring*.
  [en.wikipedia.org](https://en.wikipedia.org/wiki/Interval_edge_coloring)
* [CP26] Casselgren, C. J. and Petrosyan, P. A. (2026). "Local measures of interval edge-uncolorability."
  [arXiv:2609.15873](https://arxiv.org/abs/2609.15873)
* [ACVW09] Asratian, A. S., Casselgren, C. J., Vandenbussche, J. and West, D. B. (2009).
  "Proper path-factors and interval edge-coloring of $(3,4)$-biregular bigraphs."
  *J. Graph Theory* 61, pp. 88--97. [arXiv:0704.2650](https://arxiv.org/abs/0704.2650)
-/

@[expose] public section

open SimpleGraph

namespace BiregularIntervalEdgeColoringConjecture

/--
`G` is **biregular bipartite** if it has a bipartition into two independent sets on each of
which the degree is constant.
-/
def IsBiregularBipartite {V : Type*} [Fintype V] (G : SimpleGraph V) [DecidableRel G.Adj] :
    Prop :=
  ∃ (c : V → Bool) (a b : ℕ), (∀ ⦃u v : V⦄, G.Adj u v → c u ≠ c v) ∧
    (∀ v, c v = false → G.degree v = a) ∧ (∀ v, c v = true → G.degree v = b)

/--
`c` is an **interval edge-coloring** of `G`: adjacent edges receive different colors, and for
every vertex `v` and any two colors `x < y` appearing on edges at `v`, every color between
`x` and `y` also appears on an edge at `v`.
-/
def IsIntervalEdgeColoring {V : Type*} (G : SimpleGraph V) (c : Sym2 V → ℕ) : Prop :=
  (∀ ⦃u v w : V⦄, G.Adj u v → G.Adj u w → v ≠ w → c s(u, v) ≠ c s(u, w)) ∧
    ∀ ⦃v u w : V⦄, G.Adj v u → G.Adj v w → ∀ x : ℕ, c s(v, u) < x → x < c s(v, w) →
      ∃ z : V, G.Adj v z ∧ c s(v, z) = x

/--
**The interval edge-coloring conjecture for biregular bipartite graphs.**

Every finite simple biregular bipartite graph has an interval edge-coloring.
-/
@[category research open, AMS 5]
theorem biregular_interval_edge_coloring_conjecture :
    ∀ {V : Type} [Fintype V] [DecidableEq V] (G : SimpleGraph V) [DecidableRel G.Adj],
      IsBiregularBipartite G → ∃ c : Sym2 V → ℕ, IsIntervalEdgeColoring G c := by
  sorry

/-- Every regular bipartite graph is biregular bipartite. -/
@[category test, AMS 5]
theorem isBiregularBipartite_of_regular {V : Type*} [Fintype V] (G : SimpleGraph V)
    [DecidableRel G.Adj] (d : ℕ) (hd : G.IsRegularOfDegree d) (hb : G.IsBipartite) :
    IsBiregularBipartite G := by
  obtain ⟨c, hc⟩ := hb
  refine ⟨fun v => c v == 1, d, d, fun u v huv => ?_, fun v _ => hd v, fun v _ => hd v⟩
  have h := hc huv
  simp only at h ⊢
  revert h
  generalize c u = x
  generalize c v = y
  revert x y
  decide

/-- The $6$-cycle is bipartite, via the parity colouring. -/
@[category test, AMS 5]
theorem isBipartite_cycleGraph_six : (cycleGraph 6).IsBipartite := by
  refine ⟨Coloring.mk (fun v => (⟨v.val % 2, Nat.mod_lt _ (by decide)⟩ : Fin 2)) ?_⟩
  intro u v h
  rw [cycleGraph_adj] at h
  revert h
  revert u v
  decide

/-- The $6$-cycle is biregular bipartite, being $2$-regular and bipartite. -/
@[category test, AMS 5]
theorem isBiregularBipartite_cycleGraph_six : IsBiregularBipartite (cycleGraph 6) :=
  isBiregularBipartite_of_regular _ 2 (fun _ => cycleGraph_degree_three_le (n := 3)) 
    isBipartite_cycleGraph_six

end BiregularIntervalEdgeColoringConjecture
