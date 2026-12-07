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
# Erdős Problem 1083

*References:*
- [erdosproblems.com/1083](https://www.erdosproblems.com/1083)
- [APST04] Aronov, Boris and Pach, János and Sharir, Micha and Tardos, Gábor, *Distinct distances in
  three and higher dimensions*. Combin. Probab. Comput. (2004), 283--293.
- [CEGSW90] Clarkson, Kenneth L. and Edelsbrunner, Herbert and Guibas, Leonidas J. and Sharir, Micha
  and Welzl, Emo, *Combinatorial complexity bounds for arrangements of curves and spheres*. Discrete
  Comput. Geom. (1990), 99--160.
- [Er46b] Erdős, P., *On sets of distances of {$n$} points*. Amer. Math. Monthly (1946), 248--250.
- [SoVu08] Solymosi, József and Vu, Van H., *Near optimal bounds for the {E}rdős distinct distances
  problem in high dimensions*. Combinatorica (2008), 113--125.
- [OAI26] OpenAI, *The higher-dimensional Erdős distinct-distances conjecture*. OpenAI Math Release
  preprint (2026).
  https://github.com/openai/math/blob/adc7f1241b42e322a6451854ab7e4b4c146bf78a/preprints/The-higher-dimensional-Erdos-distinct-distances-conjecture-September-23-2026/paper.pdf
- [Xu26] Xu, Yao, *The higher-dimensional Erdős distinct-distances bound, in Lean 4* (2026).
  https://github.com/cadamcat/distinct-distances-lean4/blob/88919b8137844c402935f0c6f2cb2ba082c054d7/DistinctDistances/Main.lean
-/

@[expose] public section

open Filter
open scoped EuclideanGeometry

namespace Erdos1083

/--
Let $d\geq 3$, and let $f_d(n)$ be the minimal $m$ such that every set of $n$ points in $\mathbb{R}^d$ determines at least $m$ distinct distances. Estimate $f_d(n)$ - in particular, is it true that $$f_d(n)=n^{\frac{2}{d}-o(1)}?$$

OpenAI [OAI26, Theorem 1.1] gives a positive answer in an unrefereed preprint:
$f_d(n) \ge c_d n^{2/d}$ for all $n \ge 2$ (`erdos_1083.variants.lower_bound`). The integer grid
$\{1, \dots, t\}^d$ gives $f_d(n) \ll n^{2/d}$, since its squared distances are integers in
$[1, d(t-1)^2]$. Xu [Xu26] gives a Lean proof of both bounds; it has no Palomar entry yet.
-/
@[category research open, question, AMS 52]
theorem erdos_1083 :
    ∀ d : ℕ, 3 ≤ d → ∃ o : ℕ → ℝ, o =o[atTop] (1 : ℕ → ℝ) ∧
      ∀ᶠ n : ℕ in atTop,
        (minimalDistinctDistances (ℝ^d) n : ℝ) = (n : ℝ) ^ ((2 : ℝ) / (d : ℝ) - o n) := by
  sorry

/--
For every $d \ge 3$ there is $c_d > 0$ such that every set of $n \ge 2$ points in $\mathbb{R}^d$
determines at least $c_d n^{2/d}$ distinct distances. This is [OAI26, Theorem 1.1], an unrefereed
preprint. Xu [Xu26] gives a Lean proof; it has no Palomar entry yet.
-/
@[category research open, AMS 52]
theorem erdos_1083.variants.lower_bound :
    ∀ d : ℕ, 3 ≤ d → ∃ c : ℝ, 0 < c ∧ ∀ n : ℕ, 2 ≤ n →
      c * (n : ℝ) ^ ((2 : ℝ) / d) ≤ minimalDistinctDistances (ℝ^d) n := by
  sorry

end Erdos1083
