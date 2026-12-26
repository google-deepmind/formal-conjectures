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
# Written on the Wall II - Conjecture 292

*Reference:*
[E. DeLaVina, Written on the Wall II, Conjectures of Graffiti.pc](https://www.uhd.edu/academics/sciences/mathematics-statistics/wowii/index.html)

The register (checked 11 December 2026) lists this conjecture as closed by a counterexample.
-/

@[expose] public section

namespace WrittenOnTheWallII.GraphConjecture292

open SimpleGraph

/--
WOWII [Conjecture 292](https://www.uhd.edu/academics/sciences/mathematics-statistics/wowii/index.html)
claims that for a simple connected graph $G$ on $n > 2$ vertices,
$$\gamma_t(G) \le k + \mathrm{res}(G),$$
where $\gamma_t(G)$ is the total domination number, $\mathrm{res}(G)$ is the residue, and $k$ is the
first step at which a zero appears in the Havel-Hakimi process: the least $i \ge 0$ such that
applying `havelHakimiStep` $i$ times to the non-increasing degree sequence gives a list that contains
$0$ or is empty.

The claim is false. Take the star $K_{1,5}$ and attach a pendant path with two new vertices at each
of its $6$ vertices ($18$ vertices, a tree). Here $\gamma_t = 12$, while $k = 3$ and the residue is
$8$, so the right side is $11$.
-/
@[category research solved, AMS 5, formal_proof using lean4 at
  "https://palomar-registry.org/entry.html?id=PALOMAR-2026-12-24-000290&version=1"]
theorem conjecture292 :
    ¬ ∀ (α : Type) [Fintype α] [DecidableEq α] (G : SimpleGraph α) [DecidableRel G.Adj],
      G.Connected → 2 < Fintype.card α →
      let d := (Finset.univ.val.map fun v => G.degree v).sort (· ≥ ·)
      let k := sInf {i | 0 ∈ havelHakimiStep^[i] d ∨ havelHakimiStep^[i] d = []}
      G.totalDominationNumber ≤ k + G.residue := by
  sorry

end WrittenOnTheWallII.GraphConjecture292
