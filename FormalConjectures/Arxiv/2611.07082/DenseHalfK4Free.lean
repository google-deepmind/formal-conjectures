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
# Seeking the dense half in $K_4$-free graphs

A bipartition $A \cup B$ of the vertices of a graph is *balanced* if $||A| - |B|| \le 1$. Let
$D(G)$ be the minimum, over all balanced bipartitions $A \cup B$ of $G$, of the larger of the
numbers of edges inside $A$ and inside $B$. Balogh, Clemen and Lidický conjectured that
$D(G) \le n^2 / 16$ for every $K_4$-free graph $G$ on $n$ vertices, which Xu and Zhang disproved.
The paper below proves $D(G) \le 0.0671 n^2 + o(n^2)$ and constructs $K_4$-free graphs with
$D(G) = 425 n^2 / 6498$. It conjectures that this construction is optimal.

*Reference:* [arxiv/2611.07082](https://arxiv.org/abs/2611.07082)
**Seeking the dense half in K₄-free graphs**
-/

@[expose] public section

namespace Arxiv.«2611.07082»

open scoped Classical in
/-- The number of edges of `G` with both endpoints in `A`. -/
noncomputable def innerEdges {n : ℕ} (G : SimpleGraph (Fin n)) (A : Finset (Fin n)) : ℕ :=
  (G.edgeFinset.filter fun e => ∀ v ∈ e, v ∈ A).card

/--
The conjecture of the paper: every $K_4$-free graph on $n$ vertices has a balanced
bipartition in which each part contains at most $425 n^2 / 6498 + o(n^2)$ edges.
-/
@[category research open, AMS 5]
theorem k4_free_balanced_bipartition (ε : ℝ) (hε : 0 < ε) :
    ∃ N : ℕ, ∀ n ≥ N, ∀ G : SimpleGraph (Fin n), G.CliqueFree 4 →
      ∃ A : Finset (Fin n), |(A.card : ℤ) - (Aᶜ.card : ℤ)| ≤ 1 ∧
        (innerEdges G A : ℝ) ≤ (425 / 6498 + ε) * n ^ 2 ∧
        (innerEdges G Aᶜ : ℝ) ≤ (425 / 6498 + ε) * n ^ 2 := by
  sorry

/--
Every sufficiently large $K_4$-free graph on $n$ vertices has a balanced bipartition
in which each part contains strictly fewer than $(671 / 10000)n^2$ edges.
The [Lean proof archive](https://doi.org/10.5281/zenodo.25446410) certifies an asymptotic
coefficient strictly below $671 / 10000$.
See the [concept DOI](https://doi.org/10.5281/zenodo.25416057) and the
[v0.5.0 release](https://github.com/shaivsaga/formal-math-shelf/releases/tag/v0.5.0).
-/
@[category research solved, AMS 5]
theorem k4_free_balanced_bipartition.variants.below_0671 :
    ∃ N : ℕ, ∀ n ≥ N, ∀ G : SimpleGraph (Fin n), G.CliqueFree 4 →
      ∃ A : Finset (Fin n), |(A.card : ℤ) - (Aᶜ.card : ℤ)| ≤ 1 ∧
        (innerEdges G A : ℝ) < (671 / 10000 : ℝ) * n ^ 2 ∧
        (innerEdges G Aᶜ : ℝ) < (671 / 10000 : ℝ) * n ^ 2 := by
  sorry

end Arxiv.«2611.07082»
