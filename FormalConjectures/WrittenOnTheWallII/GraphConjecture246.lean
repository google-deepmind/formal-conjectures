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
# Written on the Wall II - Conjecture 246

*Reference:*
[E. DeLaVina, Written on the Wall II, Conjectures of Graffiti.pc](https://www.uhd.edu/academics/sciences/mathematics-statistics/wowii/index.html)

The register (checked 11 December 2026) lists this conjecture as closed by a counterexample.
-/

@[expose] public section

namespace WrittenOnTheWallII.GraphConjecture246

open SimpleGraph

open scoped Classical in
/--
WOWII [Conjecture 246](https://www.uhd.edu/academics/sciences/mathematics-statistics/wowii/index.html)
claims that for a tree $T$, $\gamma_t(T) \ge \mu(T) - 1$, where $\gamma_t(T)$ is the total
domination number and $\mu(T)$ is the matching number.

The claim is false. Take a vertex $r$ with three neighbours: a leaf; a vertex $a$ that carries a
leaf and a pendant path $a b c d e f$, where $d$ carries a leaf; and a path $r x y z w u$, where $z$
carries a leaf ($16$ vertices). This tree has a perfect matching, so $\mu = 8$, while $\gamma_t =
6$.
-/
@[category research solved, AMS 5,
  formal_proof using lean4 at
    "https://palomar-registry.org/entry.html?id=PALOMAR-2026-12-22-000053"]
theorem conjecture246 :
    ¬ ∀ (α : Type) [Fintype α] [DecidableEq α] (G : SimpleGraph α) [DecidableRel G.Adj],
      G.IsTree → 2 ≤ Fintype.card α →
      G.matchingNumber - 1 ≤ G.totalDominationNumber := by
  sorry

end WrittenOnTheWallII.GraphConjecture246
