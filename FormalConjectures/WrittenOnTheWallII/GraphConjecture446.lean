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
# Written on the Wall II - Conjecture 446

*Reference:*
[E. DeLaVina, Written on the Wall II, Conjectures of Graffiti.pc](https://www.uhd.edu/academics/sciences/mathematics-statistics/wowii/index.html)

The register (checked 9 December 2026) lists this conjecture as open. Kaan Basmacı proved it in a
preprint with a standalone Lean 4 proof:
[doi:10.5281/zenodo.24869296](https://doi.org/10.5281/zenodo.24869296).
-/

@[expose] public section

namespace WrittenOnTheWallII.GraphConjecture446

open SimpleGraph

variable {α : Type*} [Fintype α] [DecidableEq α]

/--
WOWII [Conjecture 446](https://www.uhd.edu/academics/sciences/mathematics-statistics/wowii/index.html):

For a simple connected graph $G$ on $n > 3$ vertices,
$$\alpha_2(G) \le pN(A) + |V \setminus S|,$$
where $\alpha_2(G)$ is the 2-independence number (the largest size of a vertex set that induces a
subgraph of maximum degree at most one), $A$ is the set of vertices of minimum degree, $S$ is the
set of support vertices (the vertices adjacent to a leaf), and $pN(T)$ is the number of vertices
of $G$ with exactly one neighbour in $T$.
-/
@[category research solved, AMS 5]
theorem conjecture446 (G : SimpleGraph α) [DecidableRel G.Adj] (h : G.Connected)
    (hn : 3 < Fintype.card α) :
    let A := Finset.univ.filter fun v => G.degree v = G.minDegree
    let S := Finset.univ.filter fun v => ∃ u, G.Adj v u ∧ G.degree u = 1
    let pN : Finset α → ℕ := fun T =>
      (Finset.univ.filter fun v => (T.filter (G.Adj v)).card = 1).card
    G.alphaTwo ≤ pN A + Sᶜ.card := by
  sorry

end WrittenOnTheWallII.GraphConjecture446
