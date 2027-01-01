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
# Written on the Wall II - Conjecture 264

*Reference:*
[E. DeLaVina, Written on the Wall II, Conjectures of Graffiti.pc](https://www.uhd.edu/academics/sciences/mathematics-statistics/wowii/index.html)

The register (checked 11 December 2026) lists this conjecture as closed by a counterexample.
-/

@[expose] public section

namespace WrittenOnTheWallII.GraphConjecture264

open SimpleGraph

open scoped Classical in
/--
WOWII [Conjecture 264](https://www.uhd.edu/academics/sciences/mathematics-statistics/wowii/index.html)
claims that for a simple connected graph $G$,
$$\gamma_t(G) \ge \left\lfloor \overline{d}(C) + \overline{d}(B) \right\rfloor,$$
where $\gamma_t(G)$ is the total domination number, $C$ and $B$ are the center and the periphery,
and $\overline{d}(X)$ is the average over the vertices $v$ outside $X$ of the distance from $v$ to
$X$ ($0$ if $X$ contains every vertex).

The claim is false. Take a vertex $r$ with three branches: a path $r a b c$ where $c$ carries two
leaves, a path of length $4$, and a path $r x y$ where $y$ carries five leaves ($17$ vertices, a
tree). Here $\gamma_t = 6$, while $\overline{d}(C) = 21/8$ and $\overline{d}(B) = 31/7$, so the
right side is $7$.
-/
@[category research solved, AMS 5,
  formal_proof using lean4 at
    "https://palomar-registry.org/entry.html?id=PALOMAR-2026-12-22-000122"]
theorem conjecture264 :
    ¬ ∀ (α : Type) [Fintype α] [DecidableEq α] (G : SimpleGraph α) [DecidableRel G.Adj],
      G.Connected → 2 ≤ Fintype.card α →
      let C := Finset.univ.filter fun v => v ∈ G.center
      let B := Finset.univ.filter fun v => v ∈ G.maxEccentricityVertices
      let avg : Finset α → ℝ := fun X =>
        (∑ v ∈ Finset.univ.filter (· ∉ X), (sInf {d | ∃ x ∈ X, G.dist x v = d} : ℝ)) /
          (Finset.univ.filter (· ∉ X)).card
      ⌊avg C + avg B⌋ ≤ (G.totalDominationNumber : ℤ) := by
  sorry

end WrittenOnTheWallII.GraphConjecture264
