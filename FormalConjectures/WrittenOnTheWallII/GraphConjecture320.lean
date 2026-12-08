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
# Written on the Wall II - Conjecture 320

*Reference:*
[E. DeLaVina, Written on the Wall II, Conjectures of Graffiti.pc](https://www.uhd.edu/academics/sciences/mathematics-statistics/wowii/index.html)

The register (checked 9 December 2026) lists this conjecture as open. Kaan Basmacı proved it in a
preprint with a standalone Lean 4 proof:
[doi:10.5281/zenodo.24873599](https://doi.org/10.5281/zenodo.24873599).
-/

@[expose] public section

namespace WrittenOnTheWallII.GraphConjecture320

open SimpleGraph

variable {α : Type*} [Fintype α] [DecidableEq α]

/--
WOWII [Conjecture 320](https://www.uhd.edu/academics/sciences/mathematics-statistics/wowii/index.html):

Let $G$ be a simple connected graph on $n > 1$ vertices. If
$$\max_v \mathrm{dist}_{\mathrm{even}}(v) = \min_v \mathrm{Tdist}(v),$$
then $G$ is well totally dominated. Here $\mathrm{dist}_{\mathrm{even}}(v)$ is the number of
vertices at even distance from $v$ (including $v$), $\mathrm{Tdist}(v)$ is the sum of the
distances from $v$ to all vertices, and $G$ is well totally dominated if all its minimal total
dominating sets have the same size.
-/
@[category research solved, AMS 5]
theorem conjecture320 (G : SimpleGraph α) [DecidableRel G.Adj] (h : G.Connected)
    (hn : 1 < Fintype.card α)
    (hG : Finset.univ.sup G.distEven = ⨅ v, ∑ w, G.dist v w) :
    IsWellTotallyDominated G := by
  sorry

end WrittenOnTheWallII.GraphConjecture320
