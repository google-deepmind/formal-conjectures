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
# Written on the Wall II - Conjecture 46

*Reference:*
[E. DeLaVina, Written on the Wall II, Conjectures of Graffiti.pc](https://www.uhd.edu/academics/sciences/mathematics-statistics/wowii/index.html)

The register (checked 13 December 2026) lists this conjecture as closed by a counterexample.
-/

@[expose] public section

namespace WrittenOnTheWallII.GraphConjecture46

open SimpleGraph

open scoped Classical in
/--
WOWII [Conjecture 46](https://www.uhd.edu/academics/sciences/mathematics-statistics/wowii/index.html)
claims that for a simple connected graph $G$,
$$f(G) \ge \left\lfloor \mathrm{path}(G) - 1 + \tfrac{1}{3} \, (n \bmod \Delta(G)) \right\rfloor,$$
where $f(G)$ is the order of a largest induced forest, $\mathrm{path}(G)$ is the order of a largest
induced path, and $n \bmod \Delta(G)$ is the remainder of $n$ divided by the maximum degree. The
statement assumes at least two vertices, so that $\Delta(G) \ge 1$, as definition 32 requires.

The claim is false. Take a clique on $0, \dots, 6$ and the path $0, 7, 8, 9, 10, 11, 12$. Here
$n = 13$ and $\Delta = 7$, so $n \bmod \Delta = 6$. An induced forest has at most two vertices of
the clique, and $1, 0, 7, \dots, 12$ is an induced path, so $f = \mathrm{path} = 8$. The right side
is $\lfloor 8 - 1 + 2 \rfloor = 9$.
-/
@[category research solved, AMS 5, formal_proof using lean4 at
  "https://palomar-registry.org/entry.html?id=PALOMAR-2026-12-24-000245&version=1"]
theorem conjecture46 :
    ¬ ∀ (α : Type) [Fintype α] [DecidableEq α] [Nontrivial α]
      (G : SimpleGraph α) [DecidableRel G.Adj],
      G.Connected →
      ⌊(G.path : ℝ) - 1 + ((Fintype.card α % G.maxDegree : ℕ) : ℝ) / 3⌋ ≤
        (G.largestInducedForestSize : ℤ) := by
  sorry

end WrittenOnTheWallII.GraphConjecture46
