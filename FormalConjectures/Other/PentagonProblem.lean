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
# Nešetřil's pentagon problem

Nešetřil asked whether every cubic graph of sufficiently large girth has a homomorphism to the
$5$-cycle $C_5$ [Ne99]. The analogous statement holds for $C_3$ by Brooks' theorem and fails for
every odd cycle of length at least $7$ [Ha05], so $C_5$ is the only open case [DS11].

*References:*
* [Open Problem Garden](https://www.openproblemgarden.org/op/pentagon_problem)
* [Ne99] Nešetřil, J. (1999). "Aspects of structural combinatorics (graph homomorphisms and their
  use)." *Taiwanese J. Math.* 3, pp. 381--423.
* [Ha05] Hatami, H. (2005). "Random cubic graphs are not homomorphic to the cycle of size 7."
  *J. Combin. Theory Ser. B* 93, pp. 319--325.
  [arXiv:math/0701013](https://arxiv.org/abs/math/0701013)
* [DS11] DeVos, M., Šámal, R. (2011). "High-girth cubic graphs are homomorphic to the Clebsch
  graph." *J. Graph Theory* 66, pp. 241--259.
  [arXiv:math/0602580](https://arxiv.org/abs/math/0602580)
-/

@[expose] public section

open SimpleGraph

namespace PentagonProblem

/--
**Nešetřil's pentagon problem.** Is there a $g$ such that every cubic graph of girth at least
$g$ has a homomorphism to the $5$-cycle $C_5$ [Ne99]?
-/
@[category research open, question, AMS 5]
theorem pentagon_problem :
    ∃ g : ℕ, ∀ (V : Type) [Fintype V] (G : SimpleGraph V) [DecidableRel G.Adj],
      G.IsRegularOfDegree 3 → (g : ℕ∞) ≤ G.egirth → Nonempty (G →g cycleGraph 5) := by
  sorry

/-- For every odd $n \ge 7$ there are cubic graphs of arbitrarily large girth with no
homomorphism to $C_n$. Hatami proved this for $n = 7$ [Ha05], which implies it for every larger
odd $n$ because $C_n$ has a homomorphism to $C_7$. -/
@[category research solved, AMS 5]
theorem pentagon_problem.variants.odd_cycle (n : ℕ) (hn : Odd n) (h7 : 7 ≤ n) :
    ¬ ∃ g : ℕ, ∀ (V : Type) [Fintype V] (G : SimpleGraph V) [DecidableRel G.Adj],
      G.IsRegularOfDegree 3 → (g : ℕ∞) ≤ G.egirth → Nonempty (G →g cycleGraph n) := by
  sorry

/-- By Brooks' theorem, every cubic graph of girth at least $4$ is $3$-colourable, that is, it
has a homomorphism to $C_3 = K_3$. -/
@[category textbook, AMS 5]
theorem pentagon_problem.variants.three_cycle (V : Type) [Fintype V] (G : SimpleGraph V)
    [DecidableRel G.Adj] (hG : G.IsRegularOfDegree 3) (hg : 4 ≤ G.egirth) :
    Nonempty (G →g cycleGraph 3) := by
  sorry

/-- A weaker question from the Open Problem Garden: is there a $g$ such that every cubic graph of
girth at least $g$ has a homomorphism to the Petersen graph? A positive answer to the pentagon
problem implies it, since $C_5$ is a subgraph of the Petersen graph. -/
@[category research open, question, AMS 5]
theorem pentagon_problem.variants.petersen :
    ∃ g : ℕ, ∀ (V : Type) [Fintype V] (G : SimpleGraph V) [DecidableRel G.Adj],
      G.IsRegularOfDegree 3 → (g : ℕ∞) ≤ G.egirth → Nonempty (G →g petersenGraph) := by
  sorry

end PentagonProblem
