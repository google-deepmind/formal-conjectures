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
# Strict increase of the domination gain on hypercubes

Let $\gamma_n$ be the minimum size of a dominating set in the binary hypercube $Q_n$.
Every vertex must belong to the set or differ from one of its members in exactly one bit.
On each interval $2^m \le n \le 2^{m+1}-2$, DeVivo and Hladky conjecture that the gain
$\chi_n = 1-\gamma_n 2^{m-n}$ is strictly increasing. Comparing consecutive gains gives
the equivalent integer inequality $\gamma_{n+1}<2\gamma_n$.

* [Z. DeVivo and R. K. Hladky](https://arxiv.org/abs/2409.14621), *New Upper Bounds on
  the Minimal Domination Numbers of High-Dimensional Hypercubes*, equations (1) and (2)
  and Conjecture 5(1).
* [OEIS A000983](https://oeis.org/A000983) lists the domination numbers for small cubes.
-/

@[expose] public section

open SimpleGraph

namespace Arxiv.«2409.14621»

/-- Every dominating set must cover the all-zero word. -/
@[category test, AMS 5 94]
theorem hypercube_dominationNumber_pos (n : ℕ) : 0 < (hypercube n).dominationNumber := by
  obtain ⟨D, hD, hcard⟩ := exists_isNDominatingSet_dominationNumber (hypercube n)
  rw [← hcard, Finset.card_pos]
  rcases hD (fun _ ↦ false) with h | ⟨w, hw, _⟩
  · exact ⟨_, h⟩
  · exact ⟨w, hw⟩

/-- The zero-dimensional cube has one vertex, which dominates itself. -/
@[category test, AMS 5 94]
theorem dominationNumber_zero_cube : (hypercube 0).dominationNumber = 1 := by
  rw [dom_num_eq_computable]
  decide +kernel

/-- The step from dimension one to two lies outside the intervals and gives equality. -/
@[category test, AMS 5 94]
theorem dominationNumber_doubles :
    (hypercube 2).dominationNumber = 2 * (hypercube 1).dominationNumber := by
  rw [dom_num_eq_computable, dom_num_eq_computable]
  decide +kernel

/-- DeVivo and Hladky's Conjecture 5(1). When $n$ and $n+1$ both belong to the interval
$[2^m,2^{m+1}-2]$, the domination number of $Q_{n+1}$ is strictly less than twice that
of $Q_n$. -/
@[category research open, AMS 5 94]
theorem hypercube_dominationNumber_lt_double (m n : ℕ)
    (hl : 2 ^ m ≤ n) (hu : n + 3 ≤ 2 ^ (m + 1)) :
    (hypercube (n + 1)).dominationNumber < 2 * (hypercube n).dominationNumber := by
  sorry

end Arxiv.«2409.14621»
