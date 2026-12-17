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
# Erdős Problem 1019

*References:*
- [erdosproblems.com/1019](https://www.erdosproblems.com/1019)
- [Er64f] Erdős, P., *On extremal problems of graphs and generalized graphs*. Israel J. Math.
  (1964), 183-190.
- [Er69c] Erdős, P., *Über die in Graphen enthaltenen saturierten planaren Graphen*.
  Math. Nachr. (1969), 13-17.
- [Er71] Erdős, P., *Some unsolved problems in graph theory and combinatorial analysis*.
  Combinatorial Mathematics and its Applications (Proc. Conf., Oxford, 1969) (1971), 97-109.
-/

@[expose] public section

namespace Erdos1019

/-- A graph is planar if it has a drawing in the plane: distinct vertices go to distinct points,
each edge `uv` is drawn as an arc (an injective path) from `u` to `v` that meets no other
vertex, and arcs of distinct edges meet only at common vertices.
For an edge `uv` the drawing chooses an arc for each orientation; the conditions only compare
arcs of distinct edges, so this extra choice does not matter. -/
def IsPlanar {V : Type*} (G : SimpleGraph V) : Prop :=
  ∃ (p : V → ℝ × ℝ) (γ : ∀ u v, G.Adj u v → Path (p u) (p v)),
    Function.Injective p ∧
    (∀ u v (h : G.Adj u v), Function.Injective (γ u v h)) ∧
    (∀ u v (h : G.Adj u v) t w, γ u v h t = p w → w = u ∨ w = v) ∧
    (∀ u v (h : G.Adj u v) u' v' (h' : G.Adj u' v') t t',
      s(u, v) ≠ s(u', v') → γ u v h t = γ u' v' h' t' → ∃ w, γ u v h t = p w)

/-- A graph `G` contains a saturated planar graph on `k ≥ 3` vertices if some `k` vertices of
`G` span a subgraph `H` of `G` which is planar and has $3k-6$ edges. -/
def ContainsSaturatedPlanar {n : ℕ} (G : SimpleGraph (Fin n)) (k : ℕ) : Prop :=
  3 ≤ k ∧ ∃ S : Finset (Fin n), S.card = k ∧ ∃ H : SimpleGraph (S : Set (Fin n)),
    H ≤ G.induce (S : Set (Fin n)) ∧ IsPlanar H ∧ H.edgeSet.ncard = 3 * k - 6

/-- A graph with no edges is planar. -/
@[category test, AMS 5]
theorem isPlanar_bot (n : ℕ) : IsPlanar (⊥ : SimpleGraph (Fin n)) := by
  refine ⟨fun i ↦ (((i : ℕ) : ℝ), 0), fun _ _ h ↦ h.elim, ?_, fun _ _ h ↦ h.elim,
    fun _ _ h ↦ h.elim, fun _ _ h ↦ h.elim⟩
  intro a b hab
  simp only [Prod.mk.injEq, and_true, Nat.cast_inj] at hab
  exact Fin.ext hab

/-- The complete graph $K_5$ is not planar. -/
@[category textbook, AMS 5]
theorem not_isPlanar_top_five : ¬ IsPlanar (⊤ : SimpleGraph (Fin 5)) := by
  sorry

/--
A planar graph on $n$ vertices with $3n-6$ edges (the maximum possible) is called saturated.
Does every graph on $n$ vertices with $\lfloor n^2/4\rfloor+\lfloor \frac{n+1}{2}\rfloor$ edges
contain a saturated planar graph with $>3$ vertices?

This was proved in the affirmative by Simonovits in his PhD thesis - indeed, it must contain
either a $K_4$ or $C_l+2K_1$ for some $l\geq 3$.

We read "with $\lfloor n^2/4\rfloor+\lfloor \frac{n+1}{2}\rfloor$ edges" as "with at least that
many edges"; this is equivalent, since adding edges keeps every subgraph. We exclude the
degenerate case $n=0$, where the edge bound is $0$.
-/
@[category research solved, question, AMS 5]
theorem erdos_1019 : ∀ n ≥ 1, ∀ G : SimpleGraph (Fin n),
    n ^ 2 / 4 + (n + 1) / 2 ≤ G.edgeSet.ncard → ∃ k > 3, ContainsSaturatedPlanar G k := by
  sorry

/--
A saturated planar graph on $3$ vertices is a triangle, which by Turán's theorem is contained
in every graph on $n$ vertices with $\lfloor n^2/4\rfloor+1$ edges.
-/
@[category textbook, AMS 5]
theorem erdos_1019.variants.triangle : ∀ n, ∀ G : SimpleGraph (Fin n),
    n ^ 2 / 4 + 1 ≤ G.edgeSet.ncard → ContainsSaturatedPlanar G 3 := by
  sorry

end Erdos1019
