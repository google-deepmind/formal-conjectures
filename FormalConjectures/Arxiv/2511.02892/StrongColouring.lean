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
# Strong colouring for maximum degree 2

Let $G$ be a graph and let $H$ be a disjoint union of cliques $K_k$ on the same vertex set. The
graph $G$ is *strongly $k$-colourable* if $G \cup H$ is $k$-colourable for every such $H$.
We describe $H$ by a map `p` whose fibres are the cliques: two distinct vertices `u` and `v`
are adjacent in $H$ if and only if `p u = p v`.

*References:*
- P. Haxell, *Strong colouring for maximum degree 2*, Problem 3.1 in A. Onderko (ed.), *Open
  problems of the 33rd Workshop on Cycles and Colourings*,
  [arXiv:2511.02892](https://arxiv.org/abs/2511.02892) (2025).
- P. E. Haxell, *On the strong chromatic number*, Combinatorics, Probability and Computing 13 (6)
  (2004), 857–865.
-/

@[expose] public section

namespace Arxiv.«2511.02892»

open SimpleGraph

/-- The disjoint union of cliques whose vertex sets are the fibres of `p`. -/
def cliquesOf {V ι : Type*} (p : V → ι) : SimpleGraph V :=
  SimpleGraph.fromRel fun u v => p u = p v

/-- Let $G$ be a disjoint union of cycles and let $H$ be a disjoint union of copies of $K_4$.
Is $G \cup H$ $4$-colourable? ([Problem 3.1](https://arxiv.org/pdf/2511.02892#page=4))

The graphs share the finite vertex set `V`, and every vertex lies in one copy of $K_4$. The
cycles of $G$ need not cover `V`, so every vertex has degree $0$ or $2$ in $G$.

The answer is yes. Proved and formalized in Lean 4 by Chris Heddon (with AI assistance); see
[hexagon:2612.03958v1](https://hexagonmath.org/2612.03958v1). -/
@[category research solved, question, AMS 5, formal_proof using lean4 at
  "https://palomar-registry.org/entry.html?id=PALOMAR-2026-12-19-000231&version=1"]
theorem strong_colouring_cycles_four :
    ∀ (V : Type) [Fintype V] (G : SimpleGraph V) [DecidableRel G.Adj] (p : V → V),
      (∀ v, G.degree v = 0 ∨ G.degree v = 2) →
      (∀ v, {w | p w = p v}.ncard = 4) →
      (G ⊔ cliquesOf p).Colorable 4 := by
  sorry

/-- The general question of which [Problem 3.1](https://arxiv.org/pdf/2511.02892#page=4) is a
special case: let $G$ have maximum degree $d$ and let $H$ be a disjoint union of copies of
$K_{2d}$. Is $G \cup H$ $2d$-colourable?

A positive answer is known as the strong colouring conjecture. Haxell (2004) proved the
statement with $3d - 1$ in place of $2d$. The value $2d$ would be best possible. -/
@[category research open, question, AMS 5]
theorem strong_colouring_cycles_four.variants.two_mul :
    ∀ (d : ℕ) (V : Type) [Fintype V] (G : SimpleGraph V) [DecidableRel G.Adj] (p : V → V),
      1 ≤ d → (∀ v, G.degree v ≤ d) →
      (∀ v, {w | p w = p v}.ncard = 2 * d) →
      (G ⊔ cliquesOf p).Colorable (2 * d) := by
  sorry

/-- The $8$-cycle together with the two copies of $K_4$ on $\{0, 1, 2, 3\}$ and
$\{4, 5, 6, 7\}$ is $4$-colourable: colour $v$ by $v \bmod 4$. -/
@[category test, AMS 5]
theorem cycleGraph_eight_colorable :
    (cycleGraph 8 ⊔ cliquesOf fun v : Fin 8 => v.val / 4).Colorable 4 :=
  ⟨Coloring.mk (fun v : Fin 8 => (⟨v.val % 4, Nat.mod_lt _ (by norm_num)⟩ : Fin 4))
    (by simp only [cliquesOf]; decide)⟩

/-- The $8$-cycle has every vertex of degree $2$. -/
@[category test, AMS 5]
theorem cycleGraph_eight_degree : ∀ v : Fin 8, (cycleGraph 8).degree v = 2 := by
  decide

end Arxiv.«2511.02892»
