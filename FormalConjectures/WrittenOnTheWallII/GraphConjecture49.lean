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
# Written on the Wall II - Conjecture 49

*Reference:*
[E. DeLaVina, Written on the Wall II, Conjectures of Graffiti.pc](https://www.uhd.edu/academics/sciences/mathematics-statistics/wowii/index.html)

The register (checked 11 December 2026) lists this conjecture as closed by a counterexample.
-/

@[expose] public section

namespace WrittenOnTheWallII.GraphConjecture49

open SimpleGraph

open scoped Classical in
/--
WOWII [Conjecture 49](https://www.uhd.edu/academics/sciences/mathematics-statistics/wowii/index.html)
claims that for a simple connected graph $G$,
$$f(G) \ge \left\lceil 2 + \tfrac{1}{6} \, \mathrm{length}(\overline{G}) \right\rceil,$$
where $f(G)$ is the order of a largest induced forest and $\mathrm{length}(\overline{G})$ is the
square root of the sum of the squared degrees of the complement.

The statement assumes at least two vertices, since for $K_1$ the right side is $2$ while $f = 1$.

The claim is false: for $K_7$ with a pendant vertex ($8$ vertices), $f = 3$, while the complement
has degrees $6, 0$ and six times $1$, so the right side is $\lceil 2 + \sqrt{42}/6 \rceil = 4$.
-/
@[category research solved, AMS 5, formal_proof using lean4 at
  "https://palomar-registry.org/entry.html?id=PALOMAR-2026-12-24-000245&version=1"]
theorem conjecture49 :
    ¬ ∀ (α : Type) [Fintype α] [DecidableEq α] [Nontrivial α] (G : SimpleGraph α)
      [DecidableRel G.Adj], G.Connected →
      (⌈2 + Gᶜ.degreeL2Norm / 6⌉ : ℤ) ≤ G.largestInducedForestSize := by
  sorry

end WrittenOnTheWallII.GraphConjecture49
