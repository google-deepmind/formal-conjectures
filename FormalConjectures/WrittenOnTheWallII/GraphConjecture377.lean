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
# Written on the Wall II - Conjecture 377

*Reference:*
[E. DeLaVina, Written on the Wall II, Conjectures of Graffiti.pc](https://www.uhd.edu/academics/sciences/mathematics-statistics/wowii/index.html)

The register (checked 9 December 2026) lists this conjecture as open, with a proof submitted on 25
November 2026 that has not been reviewed. Ari Gilchrist's formal proof is registered on Palomar
(PALOMAR-2026-11-27-000090).
-/

@[expose] public section

namespace WrittenOnTheWallII.GraphConjecture377

open SimpleGraph

variable {α : Type*} [Fintype α] [DecidableEq α]

/--
WOWII [Conjecture 377](https://www.uhd.edu/academics/sciences/mathematics-statistics/wowii/index.html):

For a tree $T$ on $n > 2$ vertices,
$$\gamma_t(T) \ge \mathrm{isolates}(\langle M \rangle) + \text{upper median}(T),$$
where $\gamma_t(T)$ is the total domination number, $M$ is the set of vertices of maximum
degree, $\mathrm{isolates}(\langle M \rangle)$ is the number of vertices of $M$ with no neighbour
in $M$, and the upper median is the entry $d_{\lfloor n/2 \rfloor + 1}$ of the degree sequence
$d_1 \le \dots \le d_n$ (the median when $n$ is odd).
-/
@[category research solved, AMS 5, formal_proof using lean4 at
  "https://palomar-registry.org/entry.html?id=PALOMAR-2026-11-27-000090"]
theorem conjecture377 (T : SimpleGraph α) [DecidableRel T.Adj] (hT : T.IsTree)
    (hn : 2 < Fintype.card α) :
    let M := Finset.univ.filter fun v => T.degree v = T.maxDegree
    let upperMedian :=
      ((Finset.univ.val.map fun v => T.degree v).sort (· ≤ ·)).getD (Fintype.card α / 2) 0
    (M.filter fun v => ∀ u ∈ M, ¬ T.Adj v u).card + upperMedian ≤
      T.totalDominationNumber := by
  sorry

end WrittenOnTheWallII.GraphConjecture377
