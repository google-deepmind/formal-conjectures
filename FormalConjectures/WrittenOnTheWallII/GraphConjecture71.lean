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
# Written on the Wall II - Conjecture 71

*Reference:*
[E. DeLaVina, Written on the Wall II, Conjectures of Graffiti.pc](https://www.uhd.edu/academics/sciences/mathematics-statistics/wowii/index.html)

The register (checked 13 December 2026) lists this conjecture as closed by a counterexample.
-/

@[expose] public section

namespace WrittenOnTheWallII.GraphConjecture71

open SimpleGraph

open scoped Classical in
/--
WOWII [Conjecture 71](https://www.uhd.edu/academics/sciences/mathematics-statistics/wowii/index.html)
claims that for a simple connected graph $G$,
$$\mathrm{tree}(G) \ge \left\lfloor \tfrac{1}{3} \, \mathrm{dist}_{\mathrm{avg}}(B, V) \right\rfloor
+ \lambda_{\max}(G),$$
where $\mathrm{tree}(G)$ is the order of a largest induced tree, $B$ is the periphery,
$\mathrm{dist}_{\mathrm{avg}}(B, V)$ is the average of the positive distances from a vertex of $B$ to a
vertex, and $\lambda_{\max}(G)$ is the largest independence number of the subgraph induced by the
neighbours of a vertex. The maximum is attained, so the claim says that every vertex $v$ satisfies
the bound with $\lambda(v)$ in place of $\lambda_{\max}(G)$.

The claim is false. This is the register's own counterexample ($27$ vertices). Take two paths
$p_1 \dots p_5$ and $q_1 \dots q_5$, and a vertex $h$ adjacent to $p_5$ and $q_5$, with $p_5 q_5$ an
edge. Join $h$ and a vertex $k$ to each of seven vertices $m_1, \dots, m_7$, and give $k$ eight
leaves. Here $\mathrm{tree} = 16$, $B = \{p_1, q_1\}$, $\mathrm{dist}_{\mathrm{avg}}(B, V) = 163/26$ and
$\lambda(k) = 15$, so the right side is $\lfloor 163/78 \rfloor + 15 = 17$.
-/
@[category research solved, AMS 5, formal_proof using lean4 at
  "https://palomar-registry.org/entry.html?id=PALOMAR-2026-12-24-000245&version=1"]
theorem conjecture71 :
    ¬ ∀ (α : Type) [Fintype α] [DecidableEq α] (G : SimpleGraph α) [DecidableRel G.Adj],
      G.Connected →
      let B := Finset.univ.filter fun v => v ∈ G.maxEccentricityVertices
      let PB := (B ×ˢ Finset.univ).filter fun p => 0 < G.dist p.1 p.2
      let avgB := (∑ p ∈ PB, (G.dist p.1 p.2 : ℝ)) / PB.card
      ∀ v, ⌊avgB / 3⌋ + indepNeighborsCard G v ≤ (G.largestInducedTreeSize : ℤ) := by
  sorry

end WrittenOnTheWallII.GraphConjecture71
