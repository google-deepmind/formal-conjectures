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
# Written on the Wall II - Conjecture 81

*Reference:*
[E. DeLaVina, Written on the Wall II, Conjectures of Graffiti.pc](https://www.uhd.edu/academics/sciences/mathematics-statistics/wowii/index.html)

The register (checked 11 December 2026) lists this conjecture as closed by a counterexample.
-/

@[expose] public section

namespace WrittenOnTheWallII.GraphConjecture81

open SimpleGraph

open scoped Classical in
/--
WOWII [Conjecture 81](https://www.uhd.edu/academics/sciences/mathematics-statistics/wowii/index.html)
claims that for a simple connected graph $G$,
$$\mathrm{tree}(G) \ge \left\lceil \sqrt{2 \left(1 + \sqrt{|N(A)|}\right)} \right\rceil,$$
where $\mathrm{tree}(G)$ is the order of a largest induced tree, $A$ is the set of vertices of
minimum degree, and $N(A)$ is the set of vertices adjacent to a vertex of $A$.

The statement assumes at least two vertices, since for $K_1$ the right side is $2$ while
$\mathrm{tree}(K_1) = 1$.

The claim is false already for $K_2$: $\mathrm{tree}(K_2) = 2$, while $|N(A)| = 2$, so the right
side is $\lceil \sqrt{2 + 2\sqrt{2}} \rceil = 3$.
-/
@[category research solved, AMS 5, formal_proof using lean4 at
  "https://palomar-registry.org/entry.html?id=PALOMAR-2026-12-24-000245&version=1"]
theorem conjecture81 :
    ¬ ∀ (α : Type) [Fintype α] [DecidableEq α] [Nontrivial α] (G : SimpleGraph α)
      [DecidableRel G.Adj], G.Connected →
      let A := Finset.univ.filter fun v => G.degree v = G.minDegree
      let NA := Finset.univ.filter fun v => ∃ u ∈ A, G.Adj u v
      (⌈Real.sqrt (2 * (1 + Real.sqrt NA.card))⌉ : ℤ) ≤ G.largestInducedTreeSize := by
  sorry

end WrittenOnTheWallII.GraphConjecture81
