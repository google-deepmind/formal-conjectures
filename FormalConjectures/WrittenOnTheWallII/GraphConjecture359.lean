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
# Written on the Wall II - Conjecture 359

*Reference:*
[E. DeLaVina, Written on the Wall II, Conjectures of Graffiti.pc](https://www.uhd.edu/academics/sciences/mathematics-statistics/wowii/index.html)

The register (checked 11 December 2026) lists this conjecture as closed by a counterexample.
-/

@[expose] public section

namespace WrittenOnTheWallII.GraphConjecture359

open SimpleGraph

open scoped Classical in
/--
WOWII [Conjecture 359](https://www.uhd.edu/academics/sciences/mathematics-statistics/wowii/index.html)
claims that for a tree $T$ on $n > 2$ vertices,
$$\gamma_t(T) \ge \frac{1}{2} \mathrm{ecc}(C) + c(\langle S \cup L \rangle),$$
where $\gamma_t(T)$ is the total domination number, $C$ is the center, $\mathrm{ecc}(C)$ is the
largest distance from a vertex outside $C$ to $C$, $S$ is the set of support vertices (the vertices
adjacent to a leaf), $L$ is the set of leaves, and $c(\langle S \cup L \rangle)$ is the number of
components of the subgraph induced by $S \cup L$.

The claim is false. Take the path $x_1 \dots x_{15}$ and add a leaf at each of $x_4$, $x_7$, $x_9$
and $x_{12}$ ($19$ vertices). Here $\gamma_t = 9$, the center is $\{x_8\}$, and
$\mathrm{ecc}(C) = 7$.
The support vertices $x_2, x_4, x_7, x_9, x_{12}, x_{14}$ are pairwise non-adjacent, so
$\langle S \cup L \rangle$ has $6$ components and the right side is $7/2 + 6 = 19/2$.
-/
@[category research solved, AMS 5, formal_proof using lean4 at
  "https://palomar-registry.org/entry.html?id=PALOMAR-2026-12-24-000290&version=1"]
theorem conjecture359 :
    ¬ ∀ (α : Type) [Fintype α] [DecidableEq α] (G : SimpleGraph α) [DecidableRel G.Adj],
      G.IsTree → 2 < Fintype.card α →
      let C := Finset.univ.filter fun v => v ∈ G.center
      let eccC := (Finset.univ.filter fun v => v ∉ C).sup fun v =>
        sInf {d | ∃ x ∈ C, G.dist x v = d}
      let SL := Finset.univ.filter fun v => (∃ u, G.Adj v u ∧ G.degree u = 1) ∨ G.degree v = 1
      (eccC : ℝ) / 2 + Nat.card (G.induce (SL : Set α)).ConnectedComponent ≤
        G.totalDominationNumber := by
  sorry

end WrittenOnTheWallII.GraphConjecture359
