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
# Written on the Wall II - Conjecture 321

*Reference:*
[E. DeLaVina, Written on the Wall II, Conjectures of Graffiti.pc](https://www.uhd.edu/academics/sciences/mathematics-statistics/wowii/index.html)

The register (checked 9 December 2026) lists this conjecture as open, with a proof submitted on 4
December 2026 that has not been reviewed. Kaan Basmacı proved it in a preprint with a standalone
Lean 4 proof: [doi:10.5281/zenodo.24873599](https://doi.org/10.5281/zenodo.24873599).
-/

@[expose] public section

namespace WrittenOnTheWallII.GraphConjecture321

open SimpleGraph

variable {α : Type*} [Fintype α] [DecidableEq α]

/--
WOWII [Conjecture 321](https://www.uhd.edu/academics/sciences/mathematics-statistics/wowii/index.html):

Let $G$ be a simple connected graph on $n > 1$ vertices. If
$$\mathrm{ecc}_{\mathrm{avg}}(G) \ge \frac{1}{3} \max_v \mathrm{Tdist}(v),$$
then $G$ is well totally dominated. Here $\mathrm{ecc}_{\mathrm{avg}}(G)$ is the average
eccentricity, $\mathrm{Tdist}(v)$ is the sum of the distances from $v$ to all vertices, and $G$
is well totally dominated if all its minimal total dominating sets have the same size.
-/
@[category research solved, AMS 5]
theorem conjecture321 (G : SimpleGraph α) [DecidableRel G.Adj] (h : G.Connected)
    (hn : 1 < Fintype.card α)
    (hG : ((Finset.univ.sup fun v => ∑ w, G.dist v w : ℕ) : ℝ) / 3 ≤
      G.averageEccentricity) :
    IsWellTotallyDominated G := by
  sorry

end WrittenOnTheWallII.GraphConjecture321
