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
# Written on the Wall II - Conjecture 300

*Reference:*
[E. DeLaVina, Written on the Wall II, Conjectures of Graffiti.pc](http://cms.uhd.edu/faculty/delavinae/research/wowII/all.html#conj300)
-/

@[expose] public section

namespace WrittenOnTheWallII.GraphConjecture300

open SimpleGraph

variable {α : Type*} [Fintype α] [DecidableEq α] [Nonempty α]

/--
WOWII [Conjecture 300](http://cms.uhd.edu/faculty/delavinae/research/wowII/all.html#conj300):

For a simple connected graph $G$ on $n > 2$ vertices,
$$\gamma_t(G) \le \frac{n + \operatorname{freq}(l_{\min})}{2},$$
where $\gamma_t(G)$ is the total domination number, $l(v)$ is the independence number of the
subgraph induced by the neighbourhood of $v$, and $\operatorname{freq}(l_{\min})$ is the number of
vertices $v$ with $l(v) = \min_w l(w)$.
-/
@[category research open, AMS 5]
theorem conjecture300 (G : SimpleGraph α) (h : G.Connected) (hn : 2 < Fintype.card α) :
    let lMin := (Finset.univ.image (indepNeighborsCard G)).min' (by simp)
    let freqLMin := (Finset.univ.filter fun v => indepNeighborsCard G v = lMin).card
    (G.totalDominationNumber : ℝ) ≤ (Fintype.card α + freqLMin) / 2 := by
  sorry

end WrittenOnTheWallII.GraphConjecture300
