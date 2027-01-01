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
# Šoltés's problem

The Wiener index $W(G)$ of a connected graph $G$ is the sum of the distances between all
unordered pairs of vertices. Šoltés asked for all graphs whose Wiener index does not change when
any one vertex is deleted. The cycle $C_{11}$ is the only known example. Dobrynin [Do26] found a
graph on $2400$ vertices in which $1920$ vertices, a fraction of $4/5$, have this property.

*References:*
- [Wolfram MathWorld](https://mathworld.wolfram.com/SoltesProblem.html)
- [So91] Šoltés, Ľ., *Transmission in graphs: a bound and vertex removing*. Math. Slovaca 41
  (1991), 11--16. [dml.cz](https://dml.cz/handle/10338.dmlcz/132387)
- [KMS18] Knor, M., Majstorović, S. and Škrekovski, R., *Graphs preserving Wiener index upon
  vertex removal*. Appl. Math. Comput. 338 (2018), 25--32.
- [BKS23] Bašić, N., Knor, M. and Škrekovski, R., *On regular graphs with Šoltés vertices*.
  Ars Math. Contemp. 25 (2025), #P2.01. [arXiv:2303.11996](https://arxiv.org/abs/2303.11996)
- [KST23] Knor, M., Škrekovski, R. and Tepeh, A., *Selected topics on Wiener index*. Ars Math.
  Contemp. 24 (2024), #P4.07. [arXiv:2303.11405](https://arxiv.org/abs/2303.11405)
- [Do26] Dobrynin, A. A., *A 4-regular graph with 4/5 of its vertices satisfying the Šoltés
  property*. [arXiv:2611.09416](https://arxiv.org/abs/2611.09416)
-/

@[expose] public section

open SimpleGraph

namespace SoltesProblem

variable {V : Type*} [Fintype V] [DecidableEq V]

/-- A vertex $v$ of a connected graph $G$ is a *Šoltés vertex* if $G - v$ is connected and
$W(G - v) = W(G)$. -/
def IsSoltesVertex (G : SimpleGraph V) (v : V) : Prop :=
  G.Connected ∧ (G.induce {v}ᶜ).Connected ∧ wienerIndex (G.induce {v}ᶜ) = wienerIndex G

/-- A *Šoltés graph* is a connected graph in which every vertex is a Šoltés vertex. -/
def IsSoltesGraph (G : SimpleGraph V) : Prop :=
  G.Connected ∧ ∀ v, IsSoltesVertex G v

/--
The cycle $C_{11}$ is the only Šoltés graph, that is, the only connected graph $G$ such that
$W(G - v) = W(G)$ for every vertex $v$.

Šoltés [So91, p. 16] asked for all such graphs and noted that only $C_{11}$ is known. The conjecture
that there is no other one is [BKS23, Conjecture 16]; see also [KST23, Conjecture 51].
-/
-- Formalisation note: a deleted cut vertex leaves a disconnected graph, whose Wiener index is
-- infinite by convention. `SimpleGraph.dist` is `0` between different components, so connectedness
-- of `G` and of `G - v` is part of the definitions above.
@[category research open, AMS 5]
theorem soltes_problem :
    ∀ {V : Type} [Fintype V] [DecidableEq V] (G : SimpleGraph V),
      IsSoltesGraph G → Nonempty (G ≃g cycleGraph 11) := by
  sorry

/-- Bašić, Knor and Škrekovski [BKS23, Conjecture 1] conjecture that every Šoltés graph is
regular. -/
@[category research open, AMS 5]
theorem soltes_problem.variants.regular :
    ∀ {V : Type} [Fintype V] [DecidableEq V] (G : SimpleGraph V) [DecidableRel G.Adj],
      IsSoltesGraph G → ∃ d, G.IsRegularOfDegree d := by
  sorry

/-- Bašić, Knor and Škrekovski [BKS23, Conjecture 2] conjecture that every Šoltés graph is
vertex-transitive. -/
@[category research open, AMS 5]
theorem soltes_problem.variants.vertex_transitive :
    ∀ {V : Type} [Fintype V] [DecidableEq V] (G : SimpleGraph V),
      IsSoltesGraph G → ∀ u v : V, ∃ φ : G ≃g G, φ u = v := by
  sorry

/-- Knor, Majstorović and Škrekovski [KMS18], see [KST23, Theorem 41]: a graph on $n$ vertices with
minimum degree at least $n / 2$ has no Šoltés vertex. -/
@[category research solved, AMS 5]
theorem soltes_problem.variants.dense (G : SimpleGraph V) [DecidableRel G.Adj]
    (h : Fintype.card V ≤ 2 * G.minDegree) (v : V) : ¬ IsSoltesVertex G v := by
  sorry

/-- The cycle $C_{11}$ has Wiener index $165$. -/
@[category test, AMS 5]
theorem wienerIndex_cycleGraph_eleven : wienerIndex (cycleGraph 11) = 165 := by
  rw [wiener_eq_computable]
  decide +kernel

/-- The cycle $C_{11}$ is a Šoltés graph. -/
@[category test, AMS 5]
theorem isSoltesGraph_cycleGraph_eleven : IsSoltesGraph (cycleGraph 11) := by
  refine ⟨connected_cycleGraph_add_one, fun v ↦ ⟨connected_cycleGraph_add_one, ?_, ?_⟩⟩
  · revert v
    decide +kernel
  · rw [wiener_eq_computable, wiener_eq_computable]
    revert v
    decide +kernel

/-- The cycle $C_{10}$ is not a Šoltés graph. -/
@[category test, AMS 5]
theorem not_isSoltesGraph_cycleGraph_ten : ¬ IsSoltesGraph (cycleGraph 10) := by
  intro h
  have := (h.2 0).2.2
  rw [wiener_eq_computable, wiener_eq_computable] at this
  revert this
  decide +kernel

end SoltesProblem
