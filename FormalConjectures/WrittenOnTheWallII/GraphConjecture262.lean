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
# Written on the Wall II - Conjecture 262

*Reference:*
[E. DeLaVina, Written on the Wall II, Conjectures of Graffiti.pc](https://www.uhd.edu/academics/sciences/mathematics-statistics/wowii/index.html)

The register (checked 11 December 2026) lists this conjecture as closed by a counterexample.
-/

@[expose] public section

namespace WrittenOnTheWallII.GraphConjecture262

open SimpleGraph

open scoped Classical in
/--
WOWII [Conjecture 262](https://www.uhd.edu/academics/sciences/mathematics-statistics/wowii/index.html)
claims that for a tree $T$, $\gamma_t(T) \ge \frac{1}{2} |N(S)|$, where $\gamma_t(T)$ is the total
domination number, $S$ is the set of vertices of degree $2$, and $N(S)$ is the set of vertices
adjacent to a vertex of $S$.

The claim is false. Take a vertex with three pendant paths with $5$, $5$ and $6$ edges ($17$
vertices). Every vertex is adjacent to a vertex of degree $2$, so $|N(S)| = 17$, while $\gamma_t =
8$.
-/
@[category research solved, AMS 5,
  formal_proof using lean4 at
    "https://palomar-registry.org/entry.html?id=PALOMAR-2026-12-22-000053"]
theorem conjecture262 :
    ¬ ∀ (α : Type) [Fintype α] [DecidableEq α] (G : SimpleGraph α) [DecidableRel G.Adj],
      G.IsTree → 2 ≤ Fintype.card α →
      let S := Finset.univ.filter fun v => G.degree v = 2
      let NS := Finset.univ.filter fun v => ∃ u ∈ S, G.Adj u v
      (NS.card : ℝ) / 2 ≤ G.totalDominationNumber := by
  sorry

end WrittenOnTheWallII.GraphConjecture262
