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
# Written on the Wall II - Conjecture 311

*Reference:*
[E. DeLaVina, Written on the Wall II, Conjectures of Graffiti.pc](https://www.uhd.edu/academics/sciences/mathematics-statistics/wowii/index.html)

The register (checked 11 December 2026) lists this conjecture as closed by a counterexample.
-/

@[expose] public section

namespace WrittenOnTheWallII.GraphConjecture311

open SimpleGraph

/--
WOWII [Conjecture 311](https://www.uhd.edu/academics/sciences/mathematics-statistics/wowii/index.html)
claims that for a simple connected graph $G$ on $n > 2$ vertices,
$$\gamma_t(G) \le \mathrm{rad}(G) + |\{v : K(v) = K_{\min}\}|,$$
where $\gamma_t(G)$ is the total domination number, $\mathrm{rad}(G)$ is the radius, $K(v)$ is the
number of copies of $K_4$ that contain $v$, and $K_{\min}$ is the smallest $K(v)$.

The claim is false. Take a vertex $c$ and three copies of $K_4$, and join $c$ by an edge to one
vertex of each copy ($13$ vertices). Here $\gamma_t = 4$. The radius is $2$, and $c$ is the only
vertex in no $K_4$, so the right side is $3$.
-/
@[category research solved, AMS 5, formal_proof using lean4 at
  "https://palomar-registry.org/entry.html?id=PALOMAR-2026-12-24-000290&version=1"]
theorem conjecture311 :
    ¬ ∀ (α : Type) [Fintype α] [DecidableEq α] (G : SimpleGraph α) [DecidableRel G.Adj],
      G.Connected → 2 < Fintype.card α →
      let K : α → ℕ := fun v => ((G.cliqueFinset 4).filter fun s => v ∈ s).card
      let M := Finset.univ.filter fun v => ∀ w, K v ≤ K w
      (G.totalDominationNumber : ℕ∞) ≤ G.radius + M.card := by
  sorry

end WrittenOnTheWallII.GraphConjecture311
