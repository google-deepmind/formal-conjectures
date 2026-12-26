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
# Written on the Wall II - Conjecture 286

*Reference:*
[E. DeLaVina, Written on the Wall II, Conjectures of Graffiti.pc](https://www.uhd.edu/academics/sciences/mathematics-statistics/wowii/index.html)

The register (checked 11 December 2026) lists this conjecture as closed by a counterexample.
-/

@[expose] public section

namespace WrittenOnTheWallII.GraphConjecture286

open SimpleGraph

/--
WOWII [Conjecture 286](https://www.uhd.edu/academics/sciences/mathematics-statistics/wowii/index.html)
claims that for a simple connected graph $G$ on $n > 2$ vertices,
$$\gamma_t(G) \le \mu(G) + |\{T(w) : T(w) = T_{\max}\}|,$$
where $\gamma_t(G)$ is the total domination number, $\mu(G)$ is the matching number, $T(v)$ is the
number of triangles at $v$, and $T_{\max}$ is the largest $T(v)$. Read literally, the set has one
element. This statement uses the number of vertices $w$ with $T(w) = T_{\max}$ instead, which is at
least $1$, so it is the weaker claim.

The claim is false. Take the diamond $K_4 - e$, add a leaf at one of its two vertices of degree $3$,
and attach a pendant path with two new vertices at each of these $5$ vertices ($15$ vertices). Here
$\gamma_t = 10$ and $\mu = 7$, and exactly two vertices lie in the largest number of triangles,
namely two. So the right side is $9$.
-/
@[category research solved, AMS 5, formal_proof using lean4 at
  "https://palomar-registry.org/entry.html?id=PALOMAR-2026-12-24-000290&version=1"]
theorem conjecture286 :
    ¬ ∀ (α : Type) [Fintype α] [DecidableEq α] (G : SimpleGraph α) [DecidableRel G.Adj],
      G.Connected → 2 < Fintype.card α →
      let T := Finset.univ.sup fun v => numTrianglesAtVertex G v
      (G.totalDominationNumber : ℝ) ≤
        G.matchingNumber + (Finset.univ.filter fun v => numTrianglesAtVertex G v = T).card := by
  sorry

end WrittenOnTheWallII.GraphConjecture286
