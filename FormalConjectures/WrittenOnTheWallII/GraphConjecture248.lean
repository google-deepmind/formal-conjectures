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
# Written on the Wall II - Conjecture 248

*Reference:*
[E. DeLaVina, Written on the Wall II, Conjectures of Graffiti.pc](https://www.uhd.edu/academics/sciences/mathematics-statistics/wowii/index.html)

The register (checked 11 December 2026) lists this conjecture as closed by a counterexample.
-/

@[expose] public section

namespace WrittenOnTheWallII.GraphConjecture248

open SimpleGraph

/--
WOWII [Conjecture 248](https://www.uhd.edu/academics/sciences/mathematics-statistics/wowii/index.html)
claims that for a simple connected graph $G$ with $\mathrm{girth}(G) \ge 6$,
$$\gamma_t(G) \ge \sqrt{2 p(G)},$$
where $\gamma_t(G)$ is the total domination number and $p(G)$ is the path covering number (the
minimum number of vertex-disjoint paths that cover all vertices). Here $\mathrm{girth}(G)$ is the
length of a shortest cycle, and `SimpleGraph.girth` is $0$ for an acyclic graph, so trees are
excluded.

The claim is false. Let $G$ be the $6$-cycle with $10$ pendant vertices attached to one cycle
vertex $v$, so $n = 16$ and $\mathrm{girth}(G) = 6$. Then
$\gamma_t(G) = 4$. Only one path of a cover passes through $v$, and it contains at most two
pendant vertices, so $p(G) \ge 9$ and $\sqrt{2 p(G)} \ge \sqrt{18} > 4$.
-/
@[category research solved, AMS 5,
  formal_proof using lean4 at
    "https://palomar-registry.org/entry.html?id=PALOMAR-2026-12-22-000122"]
theorem conjecture248 :
    ¬ ∀ (α : Type) [Fintype α] [DecidableEq α] (G : SimpleGraph α),
      G.Connected → 6 ≤ G.girth →
      √(2 * (G.pathCoverNumber : ℝ)) ≤ G.totalDominationNumber := by
  sorry

end WrittenOnTheWallII.GraphConjecture248
