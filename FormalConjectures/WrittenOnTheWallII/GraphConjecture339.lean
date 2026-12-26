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
# Written on the Wall II - Conjecture 339

*Reference:*
[E. DeLaVina, Written on the Wall II, Conjectures of Graffiti.pc](https://www.uhd.edu/academics/sciences/mathematics-statistics/wowii/index.html)

The register (checked 11 December 2026) lists this conjecture as closed by a counterexample.
-/

@[expose] public section

namespace WrittenOnTheWallII.GraphConjecture339

open SimpleGraph

open scoped Classical in
/--
WOWII [Conjecture 339](https://www.uhd.edu/academics/sciences/mathematics-statistics/wowii/index.html)
claims that for a tree $T$ on $n > 2$ vertices,
$$\gamma_t(T) \le \mathrm{ecc}(B) + \mathrm{modemax}(T) \, \gamma(T),$$
where $\gamma_t(T)$ and $\gamma(T)$ are the total domination and domination numbers, $B$ is the
periphery (the vertices of maximum eccentricity), $\mathrm{ecc}(B)$ is the largest distance from a
vertex outside $B$ to $B$, and $\mathrm{modemax}(T)$ is the largest most frequent degree.

The claim is false. Take a vertex $r$ with five branches: three paths of length $3$ from $r$; a path
$r u w$ with two leaves at $w$; and a path $r x y$ with one leaf at $x$ and two leaves at $y$
($19$ vertices). Here $\gamma_t = 10$, while the right side is $9$.
-/
@[category research solved, AMS 5, formal_proof using lean4 at
  "https://palomar-registry.org/entry.html?id=PALOMAR-2026-12-24-000290&version=1"]
theorem conjecture339 :
    ¬ ∀ (α : Type) [Fintype α] [DecidableEq α] (G : SimpleGraph α) [DecidableRel G.Adj],
      G.IsTree → 2 < Fintype.card α →
      let B := Finset.univ.filter fun v => v ∈ G.maxEccentricityVertices
      let eccB := (Finset.univ.filter fun v => v ∉ B).sup fun v =>
        sInf {d | ∃ x ∈ B, G.dist x v = d}
      let f : ℕ → ℕ := fun d => (Finset.univ.filter fun v => G.degree v = d).card
      let modemax :=
        (Finset.univ.filter fun v => ∀ u, f (G.degree u) ≤ f (G.degree v)).sup fun v => G.degree v
      G.totalDominationNumber ≤ eccB + modemax * G.dominationNumber := by
  sorry

end WrittenOnTheWallII.GraphConjecture339
