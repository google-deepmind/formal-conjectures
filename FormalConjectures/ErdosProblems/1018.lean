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
# Erdős Problem 1018

*References:*
- [erdosproblems.com/1018](https://www.erdosproblems.com/1018)
- [Er71] Erdős, P., *Some unsolved problems in graph theory and combinatorial analysis*.
  Combinatorial Mathematics and its Applications (Proc. Conf., Oxford, 1969) (1971), 97-109.
- [KoPy88] Kostochka, A. and Pyber, L., *Small topological complete subgraphs of "dense"
  graphs*. Combinatorica (1988), 83-86.
-/

@[expose] public section

open Filter Topology

namespace Erdos1018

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

/-- `HasSmallNonplanar ε C` holds if, for all large `n`, every graph on `n` vertices with at
least $n^{1+\varepsilon}$ edges contains a non-planar subgraph on at most `C` vertices.
Since planarity passes to subgraphs, it suffices to look at induced subgraphs. -/
def HasSmallNonplanar (ε : ℝ) (C : ℕ) : Prop :=
  ∀ᶠ n in atTop, ∀ G : SimpleGraph (Fin n), (n : ℝ) ^ (1 + ε) ≤ G.edgeSet.ncard →
    ∃ S : Finset (Fin n), S.card ≤ C ∧ ¬ IsPlanar (G.induce (S : Set (Fin n)))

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
Let $\epsilon>0$. Is there a constant $C_\epsilon$ such that, for all large $n$, every graph on $n$
vertices with at least $n^{1+\epsilon}$ edges must contain a subgraph on at most $C_\epsilon$
vertices which is non-planar?

This was solved in the affirmative by Kostochka and Pyber [KoPy88], who proved that $G$ must
contain a subdivision of $K_5$ (which is non-planar) with $O_\epsilon(1)$ many vertices.
-/
@[category research solved, question, AMS 5]
theorem erdos_1018 : ∀ ε > (0 : ℝ), ∃ C : ℕ, HasSmallNonplanar ε C := by
  sorry

/--
Erdős [Er71] writes it is 'not difficult to see' that $C_\epsilon\to \infty$ as $\epsilon\to 0$.
That is, for every $C$, the property fails with constant $C$ for all small enough
$\epsilon>0$.
-/
@[category research solved, AMS 5]
theorem erdos_1018.variants.tendsto_top (C : ℕ) :
    ∀ᶠ ε in 𝓝[>] (0 : ℝ), ¬ HasSmallNonplanar ε C := by
  sorry

end Erdos1018
