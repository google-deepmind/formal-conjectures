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
# Erdős Problem 734

*References:*
- [erdosproblems.com/734](https://www.erdosproblems.com/734)
- [Er81] Erdős, P., On the combinatorial problems which I would most like to see solved.
  Combinatorica (1981), 25-42.
- [dBEr48] de Bruijn, N. G. and Erdős, P., On a combinatorial problem. Nederl. Akad. Wetensch.,
  Proc. (1948), 1277--1279 = Indagationes Math. 10, 421--423.
- [EDFP85] Erdős, P., Duke, R. A., Fowler, J. C., and Phelps, K. T., On the number of blocks of a
  given size in a pairwise balanced design. Congressus Numerantium 48 (1985), 61--64.
- [Ka26] Kawane, R. R., *Erdős Problem #734: Sharp Power-Law Lower Bounds, Refutation of the
  1985 $\sqrt{r}$ Conjecture, and Universal Subset Rigidity in Pairwise Balanced Designs*.
  Zenodo (2026), [10.5281/zenodo.25137750](https://doi.org/10.5281/zenodo.25137750).
-/

@[expose] public section

namespace Erdos734

open Filter Asymptotics

/--
Find, for all large $n$, a non-trivial pairwise balanced block design $A_1,\ldots,A_m\subseteq
\{1,\ldots,n\}$ such that, for all $t$, there are $O(n^{1/2})$ many $i$ such that $\lvert
A_i\rvert=t$.
-/
@[category research open, AMS 5]
theorem erdos_734 :
    ∃ C : ℝ, 0 < C ∧ ∀ᶠ n : ℕ in atTop,
    ∃ H : Finset (Finset (Fin n)), H.IsPairwiseBalancedDesign ∧
      (∀ e ∈ H, e.card < n) ∧ ∀ t : ℕ,
        ({e ∈ H | e.card = t}.card : ℝ) ≤ C * Real.sqrt n := by
  sorry

/--
Kawane [Ka26] proved that in any non-trivial pairwise balanced design on $n$ points, the maximum
block-size multiplicity is at least $(3 - o(1))\sqrt{n}$: for every $C < 3$, eventually no
non-trivial pairwise balanced design on $n$ points has at most $C \sqrt{n}$ blocks of each size.
-/
@[category research solved, AMS 5]
theorem erdos_734.variants.lower_bound_three_sqrt :
    ∀ C : ℝ, C < 3 → ∀ᶠ n : ℕ in atTop,
      ∀ H : Finset (Finset (Fin n)), H.IsPairwiseBalancedDesign →
        (∀ e ∈ H, e.card < n) →
        ∃ t : ℕ, C * Real.sqrt n < ({e ∈ H | e.card = t}.card : ℝ) := by
  sorry

/--
Disproof of the Erdős–Duke–Fowler–Phelps conjecture [EDFP85, p. 64] asking whether non-trivial
pairwise balanced designs exist with at most $O(t^{1/2})$ blocks of each size $t$. Kawane [Ka26]
proved that no constant $C > 0$ satisfies $\lvert \{e \in H : \lvert e \rvert = t\} \rvert \le
C \sqrt{t}$ for all $t$ on sufficiently large $n$.
-/
@[category research solved, AMS 5]
theorem erdos_734.variants.refutation_sqrt_size :
    ¬ ∃ C : ℝ, 0 < C ∧ ∀ᶠ n : ℕ in atTop,
      ∃ H : Finset (Finset (Fin n)), H.IsPairwiseBalancedDesign ∧
        (∀ e ∈ H, e.card < n) ∧ ∀ t : ℕ,
          ({e ∈ H | e.card = t}.card : ℝ) ≤ C * Real.sqrt t := by
  sorry

/--
Linear strengthening of the refutation of [EDFP85]: Kawane [Ka26] proved that for every $C < 4$,
eventually no non-trivial pairwise balanced design on $n$ points satisfies
$\lvert \{e \in H : \lvert e \rvert = t\} \rvert \le C \cdot t$ for all block sizes $t$.
-/
@[category research solved, AMS 5]
theorem erdos_734.variants.linear_multiplicity_lower_bound :
    ∀ C : ℝ, C < 4 → ∀ᶠ n : ℕ in atTop,
      ∀ H : Finset (Finset (Fin n)), H.IsPairwiseBalancedDesign →
        (∀ e ∈ H, e.card < n) →
        ∃ t : ℕ, C * (t : ℝ) < ({e ∈ H | e.card = t}.card : ℝ) := by
  sorry

end Erdos734
