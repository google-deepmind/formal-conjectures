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
# Written on the Wall II - Conjecture 270

*Reference:*
[E. DeLaVina, Written on the Wall II, Conjectures of Graffiti.pc](https://www.uhd.edu/academics/sciences/mathematics-statistics/wowii/index.html)

The register (checked 11 December 2026) lists this conjecture as closed by a counterexample.
-/

@[expose] public section

namespace WrittenOnTheWallII.GraphConjecture270

open SimpleGraph

/--
WOWII [Conjecture 270](https://www.uhd.edu/academics/sciences/mathematics-statistics/wowii/index.html)
claims that for a simple connected graph $G$ with $\delta(G) \le 3$,
$$\gamma_t(G) \ge \frac{|S|}{2},$$
where $\gamma_t(G)$ is the total domination number, $\delta(G)$ is the minimum degree,
$\mathrm{even}(v)$ is the number of vertices at even distance from $v$ (including $v$), and $S$ is
the set of vertices $v$ at which $\mathrm{even}(v)$ is largest.

The claim is false for the star $K_{1,5}$: $\gamma_t(K_{1,5}) = 2$, while each leaf has
$\mathrm{even} = 5$ and the centre has $\mathrm{even} = 1$, so $|S| / 2 = 5/2$.
-/
@[category research solved, AMS 5,
  formal_proof using lean4 at
    "https://palomar-registry.org/entry.html?id=PALOMAR-2026-12-22-000053"]
theorem conjecture270 :
    ¬ ∀ (α : Type) [Fintype α] [DecidableEq α] (G : SimpleGraph α) [DecidableRel G.Adj],
      G.Connected → 2 ≤ Fintype.card α → G.minDegree ≤ 3 →
      let S := Finset.univ.filter fun v => ∀ w, distEven G w ≤ distEven G v
      (S.card : ℝ) / 2 ≤ G.totalDominationNumber := by
  sorry

end WrittenOnTheWallII.GraphConjecture270
