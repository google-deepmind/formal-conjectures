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
# Written on the Wall II - Conjecture 55

*Reference:*
[E. DeLaVina, Written on the Wall II, Conjectures of Graffiti.pc](https://www.uhd.edu/academics/sciences/mathematics-statistics/wowii/index.html)

The register (checked 11 December 2026) lists this conjecture as closed by a counterexample.
-/

@[expose] public section

namespace WrittenOnTheWallII.GraphConjecture55

open SimpleGraph

open scoped Classical in
/--
WOWII [Conjecture 55](https://www.uhd.edu/academics/sciences/mathematics-statistics/wowii/index.html)
claims that for a simple connected graph $G$,
$$f(G) \ge \left\lceil \min_v \mathrm{even}(v) - 1 + \tfrac{1}{3} |N(A)| \right\rceil,$$
where $f(G)$ is the order of a largest induced forest, $\mathrm{even}(v)$ is the number of vertices
at even distance from $v$ (including $v$), $A$ is the set of vertices of minimum degree, and $N(A)$
is the set of vertices adjacent to a vertex of $A$. The minimum is attained, so the claim says that
some vertex $v$ satisfies the bound.

The claim is false. Take the vertices $0, \dots, 7$ and the edges $03, 04, 05, 07, 13, 15, 16, 17,
24, 25, 26, 27, 34, 36, 46, 57$. This graph is $4$-regular, so $A$ and $N(A)$ are all $8$ vertices.
Here $f = 4$ and the smallest $\mathrm{even}(v)$ is $4$, so the right side is
$\lceil 17/3 \rceil = 6$. The graph is still a counterexample if $\mathrm{even}(v)$ does not count
$v$ itself: then the right side is $\lceil 14/3 \rceil = 5$.

The linked Lean proof uses a smaller counterexample, with $7$ vertices.
-/
@[category research solved, AMS 5, formal_proof using lean4 at
  "https://palomar-registry.org/entry.html?id=PALOMAR-2026-12-24-000245&version=1"]
theorem conjecture55 :
    ¬ ∀ (α : Type) [Fintype α] [DecidableEq α] (G : SimpleGraph α) [DecidableRel G.Adj],
      G.Connected →
      let A := Finset.univ.filter fun v => G.degree v = G.minDegree
      let NA := Finset.univ.filter fun v => ∃ u ∈ A, G.Adj u v
      ∃ v, (⌈(distEven G v : ℝ) - 1 + NA.card / 3⌉ : ℤ) ≤ G.largestInducedForestSize := by
  sorry

end WrittenOnTheWallII.GraphConjecture55
