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
# Written on the Wall II - Conjecture 356

*Reference:*
[E. DeLaVina, Written on the Wall II, Conjectures of Graffiti.pc](https://www.uhd.edu/academics/sciences/mathematics-statistics/wowii/index.html)

The register (checked 9 December 2026) lists this conjecture as open, with a proof submitted on 4
December 2026 that has not been reviewed.
-/

@[expose] public section

namespace WrittenOnTheWallII.GraphConjecture356

open SimpleGraph

variable {α : Type*} [Fintype α] [DecidableEq α]

/--
WOWII [Conjecture 356](https://www.uhd.edu/academics/sciences/mathematics-statistics/wowii/index.html):

For a tree $T$ on $n > 2$ vertices,
$$\gamma_t(T) \ge |C| \cdot \mathrm{dist}_{\mathrm{avg}}(L),$$
where $\gamma_t(T)$ is the total domination number, $C$ is the center of $T$, $L$ is the set of
leaves, and $\mathrm{dist}_{\mathrm{avg}}(L)$ is the average of the positive distances
$\mathrm{dist}(v, L)$ over the vertices $v$ of $T$.
-/
@[category research solved, AMS 5, formal_proof using lean4 at
  "https://palomar-registry.org/entry.html?id=PALOMAR-2026-12-15-000039"]
theorem conjecture356 (T : SimpleGraph α) [DecidableRel T.Adj] (hT : T.IsTree)
    (hn : 2 < Fintype.card α) :
    let L : Set α := {v | T.degree v = 1}
    let P := Finset.univ.filter fun v => 0 < distToSet T v L
    (T.center.ncard : ℝ) * ((∑ v ∈ P, distToSet T v L : ℕ) : ℝ) / P.card ≤
      T.totalDominationNumber := by
  sorry

end WrittenOnTheWallII.GraphConjecture356
