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
# Written on the Wall II - Conjecture 39

*Reference:*
[E. DeLaVina, Written on the Wall II, Conjectures of Graffiti.pc](https://www.uhd.edu/academics/sciences/mathematics-statistics/wowii/index.html)

The register (checked 13 December 2026) lists this conjecture as closed by a counterexample.
-/

@[expose] public section

namespace WrittenOnTheWallII.GraphConjecture39

open SimpleGraph

open scoped Classical in
/--
WOWII [Conjecture 39](https://www.uhd.edu/academics/sciences/mathematics-statistics/wowii/index.html)
claims that for a simple connected graph $G$,
$$f(G) \ge \alpha(G) + \left\lceil \tfrac{1}{3} \, \mathrm{dist}_{\mathrm{avg}}(B, V) \right\rceil,$$
where $f(G)$ is the order of a largest induced forest, $\alpha(G)$ is the independence number, $B$ is
the periphery (the vertices of maximum eccentricity), and $\mathrm{dist}_{\mathrm{avg}}(B, V)$ is the
average of the positive distances from a vertex of $B$ to a vertex.

The claim is false. This is the register's own counterexample ($24$ vertices). Take vertices $\ell$, $m$,
$r$, $x$ and $a, b, c, d$. Join $\ell$ to $a, b, c$, join $m$ and $x$ to $a, b, c, d$, and join $r$
to $b, c, d$. Give each of $\ell$, $m$, $r$, $x$ four leaves. Here $f = 21$, $\alpha = 20$ and
$\mathrm{dist}_{\mathrm{avg}}(B, V) = 212/69$, so the right side is $20 + \lceil 212/207 \rceil = 22$.
-/
@[category research solved, AMS 5, formal_proof using lean4 at
  "https://palomar-registry.org/entry.html?id=PALOMAR-2026-12-24-000245&version=1"]
theorem conjecture39 :
    ¬ ∀ (α : Type) [Fintype α] [DecidableEq α] (G : SimpleGraph α) [DecidableRel G.Adj],
      G.Connected →
      let B := Finset.univ.filter fun v => v ∈ G.maxEccentricityVertices
      let PB := (B ×ˢ Finset.univ).filter fun p => 0 < G.dist p.1 p.2
      let avgB := (∑ p ∈ PB, (G.dist p.1 p.2 : ℝ)) / PB.card
      (G.indepNum : ℤ) + ⌈avgB / 3⌉ ≤ G.largestInducedForestSize := by
  sorry

end WrittenOnTheWallII.GraphConjecture39
