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
# Written on the Wall II - Conjecture 444

*Reference:*
[E. DeLaVina, Written on the Wall II, Conjectures of Graffiti.pc](https://www.uhd.edu/academics/sciences/mathematics-statistics/wowii/index.html)

The register (checked 9 December 2026) lists this conjecture as open. Kaan Basmacı refuted it in a
preprint with a standalone Lean 4 proof:
[doi:10.5281/zenodo.24871173](https://doi.org/10.5281/zenodo.24871173).
-/

@[expose] public section

namespace WrittenOnTheWallII.GraphConjecture444

open SimpleGraph

/--
WOWII [Conjecture 444](https://www.uhd.edu/academics/sciences/mathematics-statistics/wowii/index.html)
claims that for a simple connected graph $G$ on $n > 3$ vertices,
$$\alpha_2(G) \le n - \left\lfloor \frac{dd(K_4(v))}{2} \right\rfloor,$$
where $\alpha_2(G)$ is the 2-independence number (the largest size of a vertex set that induces a
subgraph of maximum degree at most one) and $dd(K_4(v))$ is the number of distinct values of
$K_4(v)$, the number of copies of $K_4$ that contain the vertex $v$.

The claim is false: Kaan Basmacı gave a connected graph on 13 vertices with $\alpha_2 = 9$ and
$dd(K_4(v)) = 10$, so the right side is $8$.
-/
@[category research solved, AMS 5]
theorem conjecture444 :
    ¬ ∀ (α : Type) [Fintype α] [DecidableEq α] (G : SimpleGraph α) [DecidableRel G.Adj],
      G.Connected → 3 < Fintype.card α →
      let k4 : α → ℕ := fun v => ((G.cliqueFinset 4).filter (v ∈ ·)).card
      G.alphaTwo ≤ Fintype.card α - (Finset.univ.image k4).card / 2 := by
  sorry

end WrittenOnTheWallII.GraphConjecture444
