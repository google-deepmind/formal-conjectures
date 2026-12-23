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
# Written on the Wall II - Conjecture 234

*Reference:*
[E. DeLaVina, Written on the Wall II, Conjectures of Graffiti.pc](https://www.uhd.edu/academics/sciences/mathematics-statistics/wowii/index.html)

The register (checked 11 December 2026) lists this conjecture as closed by a counterexample.
-/

@[expose] public section

namespace WrittenOnTheWallII.GraphConjecture234

open SimpleGraph

open scoped Classical in
/--
WOWII [Conjecture 234](https://www.uhd.edu/academics/sciences/mathematics-statistics/wowii/index.html)
claims that for a simple connected graph $G$,
$$\gamma_t(G) \ge \frac{\mathrm{ecc}(B)}{\mathrm{modemin}(G)},$$
where $\gamma_t(G)$ is the total domination number, $B$ is the periphery (the vertices of maximum
eccentricity), $\mathrm{ecc}(B)$ is the largest distance from a vertex outside $B$ to $B$, and
$\mathrm{modemin}(G)$ is the smallest most frequent degree.

The claim is false. Take a vertex $r$ with three branches: a path $r a b c$ where $c$ carries three
leaves, a path $r x y$ where $y$ carries a leaf and a pendant path of length $2$, and a path of
length $3$ ($15$ vertices, a tree). Here $\gamma_t = 6$ and $\mathrm{ecc}(B) = 7$. The degrees $1$
and $2$ both occur $6$ times, so the smallest most frequent degree is $1$ and the right side is $7$.
-/
@[category research solved, AMS 5,
  formal_proof using lean4 at
    "https://palomar-registry.org/entry.html?id=PALOMAR-2026-12-22-000122"]
theorem conjecture234 :
    ¬ ∀ (α : Type) [Fintype α] [DecidableEq α] (G : SimpleGraph α) [DecidableRel G.Adj],
      G.Connected → 2 ≤ Fintype.card α →
      let B := Finset.univ.filter fun v => v ∈ G.maxEccentricityVertices
      let eccB := (Finset.univ.filter fun v => v ∉ B).sup fun v =>
        sInf {d | ∃ x ∈ B, G.dist x v = d}
      let f : ℕ → ℕ := fun d => (Finset.univ.filter fun v => G.degree v = d).card
      let modemin := sInf {d | ∃ v, (∀ u, f (G.degree u) ≤ f (G.degree v)) ∧ G.degree v = d}
      (eccB : ℝ) / modemin ≤ G.totalDominationNumber := by
  sorry

end WrittenOnTheWallII.GraphConjecture234
