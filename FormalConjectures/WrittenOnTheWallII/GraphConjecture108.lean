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
# Written on the Wall II - Conjecture 108

*Reference:*
[E. DeLaVina, Written on the Wall II, Conjectures of Graffiti.pc](http://cms.uhd.edu/faculty/delavinae/research/wowII/all.html#conj108)
-/

@[expose] public section

namespace WrittenOnTheWallII.GraphConjecture108

open SimpleGraph

variable {α : Type*} [Fintype α] [DecidableEq α] [Nonempty α]

open scoped Classical in
/-- The $\alpha$-core size: the number of vertices that lie in every maximum independent set. -/
noncomputable def alphaCoreCard (G : SimpleGraph α) : ℕ :=
  (Finset.univ.filter fun v => ∀ s : Finset α, G.IsNIndepSet G.indepNum s → v ∈ s).card

/--
WOWII [Conjecture 108](http://cms.uhd.edu/faculty/delavinae/research/wowII/all.html#conj108):

For a simple connected graph $G$,
$$\alpha(G) \le \max_v \operatorname{dist}_{\mathrm{even}}(v) +
  2 \left\lfloor \frac{\operatorname{ac}(G)}{3} \right\rfloor,$$
where $\alpha(G)$ is the independence number, $\operatorname{dist}_{\mathrm{even}}(v)$ is the
number of vertices at even distance from $v$, and $\operatorname{ac}(G)$ is the number of
vertices in the intersection of all maximum independent sets.
-/
@[category research open, AMS 5]
theorem conjecture108 (G : SimpleGraph α) (h : G.Connected) :
    let maxDistEven := (Finset.univ.image (distEven G)).max' (by simp)
    G.indepNum ≤ maxDistEven + 2 * (alphaCoreCard G / 3) := by
  sorry

end WrittenOnTheWallII.GraphConjecture108
