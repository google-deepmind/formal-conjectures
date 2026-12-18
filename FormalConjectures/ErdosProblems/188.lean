/-
Copyright 2025 The Formal Conjectures Authors.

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
# Erdős Problem 188

*References:*
- [erdosproblems.com/188](https://www.erdosproblems.com/188)
- [EGMRSS75] Erdős, P. and Graham, R. L. and Montgomery, P. and Rothschild, B. L. and Spencer, J.
  and Straus, E. G., Euclidean {R}amsey theorems. {II}. (1975), 529--557.
- [Ts17] Tsaturian, Sergei, A {E}uclidean {R}amsey result in the plane. Electron. J. Combin. (2017),
  Paper No. 4.35, 9.
- [CMXZ26] Currier, G., Mody, P., Xie, Z. and Zhang, J., Improved bounds for lines and
  $1$-separated sets in Euclidean Ramsey theory, arXiv:2606.17194 (2026).
- [Cr26] Crocker, C., Bounds for Erdős Problem #188: $7 \le k \le 60$, unrefereed preprint,
  Zenodo (2026), [doi:10.5281/zenodo.23151059](https://doi.org/10.5281/zenodo.23151059)
-/

@[expose] public section

namespace Erdos188

/--
The set of numbers $k$ such that $\mathbb{R}^2$ can be red/blue coloured with no pair of red
points unit distance apart, and no $k$-term arithmetic progression of blue points with distance 1.
-/
def s := { k : ℕ | ∃ blue : Set ℂ,
  (Set.univ \ blue).Pairwise (fun c₁ c₂ => dist c₁ c₂ ≠ 1) ∧
    ¬ (∃ᵉ (bs ⊆ blue) (z) (d), ‖d‖ = 1 ∧ bs.IsAPOfLengthWith k z d) }

def erdos_188.answer : ℕ := sorry

/--
What is the smallest $k$ such that $\mathbb{R}^2$ can be red/blue coloured with no pair of red
points unit distance apart, and no $k$-term arithmetic progression of blue points with distance 1?
-/
@[category research open, question value, AMS 5]
theorem erdos_188 : IsLeast s erdos_188.answer := by
  sorry

/--
Old and new problems and results in combinatorial number theory by Erdős & Graham (Page 14, 15):

It has been shown that there is a large $M$ so that it is possible to partition $\mathbb{E}^2$ into
two sets $A$ and $B$ so that $A$ contains no pair of points with distance 1 and $B$ contains no A.P.
of length $M$.
-/
@[category research solved, AMS 5, formal_proof using lean4 at
  "https://palomar-registry.org/entry.html?id=PALOMAR-2026-12-13-000001"]
theorem erdos_188.variants.nonempty : s.Nonempty := by
  sorry

/--
Old and new problems and results in combinatorial number theory by Erdős & Graham (Page 15):

How small can $M$ be made? The only estimate currently known is that $M \le 10000000$ (more or less).
In the other direction, it has just been shown by R. Juhász [Ju (79)] that we must have $M \ge 5$.
-/
@[category research solved, AMS 5, formal_proof using lean4 at
  "https://palomar-registry.org/entry.html?id=PALOMAR-2026-12-13-000001"]
theorem erdos_188.variants.estimate : (∀ k, k ∈ s → 5 ≤ k) ∧ (∃ k ∈ s, k ≤ 10000000) := by
  sorry

/--
Tsaturian [Ts17] proved $k \ge 6$. Currier, Mody, Xie and Zhang [CMXZ26] proved $k \le 6330$.
-/
@[category research solved, AMS 5]
theorem erdos_188.variants.estimate_2026 : (∀ k, k ∈ s → 6 ≤ k) ∧ (∃ k ∈ s, k ≤ 6330) := by
  sorry

/--
Crocker [Cr26] reports $7 \le k \le 60$ in an unrefereed preprint.
Computational certificates accompany the preprint.
-/
@[category research open, AMS 5]
theorem erdos_188.variants.bounds : (∀ k, k ∈ s → 7 ≤ k) ∧ (∃ k ∈ s, k ≤ 60) := by
  sorry

end Erdos188
