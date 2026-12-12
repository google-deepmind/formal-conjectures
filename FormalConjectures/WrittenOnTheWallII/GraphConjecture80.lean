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
# Written on the Wall II - Conjecture 80

*Reference:*
[E. DeLaVina, Written on the Wall II, Conjectures of Graffiti.pc](https://www.uhd.edu/academics/sciences/mathematics-statistics/wowii/index.html)

The register (checked 11 December 2026) lists this conjecture as closed by a counterexample.
-/

@[expose] public section

namespace WrittenOnTheWallII.GraphConjecture80

open SimpleGraph

open scoped Classical in
/--
WOWII [Conjecture 80](https://www.uhd.edu/academics/sciences/mathematics-statistics/wowii/index.html)
claims that for a simple connected graph $G$,
$$\mathrm{tree}(G) \ge \left\lceil \sqrt{2 \sqrt{|N(M)| + 1}} \right\rceil,$$
where $\mathrm{tree}(G)$ is the order of a largest induced tree, $M$ is the set of vertices of
maximum degree in the complement $\overline{G}$, and $N(M)$ is the set of vertices adjacent in $G$
to a vertex of $M$.

The statement assumes at least two vertices, since for $K_1$ the right side is $2$ while
$\mathrm{tree}(K_1) = 1$.

The claim is false already for $K_4$: $\mathrm{tree}(K_4) = 2$, while $M$ is all four vertices, so
the right side is $\lceil \sqrt{2 \sqrt{5}} \rceil = 3$.
-/
@[category research solved, AMS 5]
theorem conjecture80 :
    ¬ ∀ (α : Type) [Fintype α] [DecidableEq α] [Nontrivial α] (G : SimpleGraph α)
      [DecidableRel G.Adj], G.Connected →
      let M := Finset.univ.filter fun v => Gᶜ.degree v = Gᶜ.maxDegree
      let NM := Finset.univ.filter fun v => ∃ u ∈ M, G.Adj u v
      (⌈Real.sqrt (2 * Real.sqrt (NM.card + 1))⌉ : ℤ) ≤ G.largestInducedTreeSize := by
  sorry

end WrittenOnTheWallII.GraphConjecture80
