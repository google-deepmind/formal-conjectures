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
# Written on the Wall II - Conjecture 447b

*Reference:*
[E. DeLaVina, Written on the Wall II, Conjectures of Graffiti.pc](https://www.uhd.edu/academics/sciences/mathematics-statistics/wowii/index.html)

The register (checked 11 December 2026) lists this conjecture as closed by a counterexample.
-/

@[expose] public section

namespace WrittenOnTheWallII.GraphConjecture447b

open SimpleGraph

/--
WOWII [Conjecture 447b](https://www.uhd.edu/academics/sciences/mathematics-statistics/wowii/index.html)
claims that for a connected graph $G$ on $n > 3$ vertices,
$$\alpha_2(G) \le A(G) + \left\lfloor \tfrac{1}{2} \mathrm{res}(G) \right\rfloor,$$
where $\alpha_2(G)$ is the $2$-independence number (the order of a largest set inducing maximum
degree at most $1$), $A(G)$ is the annihilation number, and $\mathrm{res}(G)$ is the residue.

The claim is false. Take a vertex with three pendant paths of length $2$ ($7$ vertices). Here
$\alpha_2 = 6$, while $A = 4$ and the residue is $3$, so the right side is $5$.
-/
@[category research solved, AMS 5, formal_proof using lean4 at
  "https://palomar-registry.org/entry.html?id=PALOMAR-2026-12-23-000061"]
theorem conjecture447b :
    ¬ ∀ (α : Type) [Fintype α] [DecidableEq α] (G : SimpleGraph α) [DecidableRel G.Adj],
      G.Connected → 3 < Fintype.card α →
      G.alphaTwo ≤ G.annihilationNumber + G.residue / 2 := by
  sorry

end WrittenOnTheWallII.GraphConjecture447b
