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
# Daykin's minimum degree conjecture

A family `ℱ` of subsets of an `n`-element set `X` is *`r`-wise union* if no `r` members of `ℱ`
(repetitions allowed) have union `X`. It is *covering* if its members have union `X`. The minimum
degree of `ℱ` is the least number of members of `ℱ` that contain a given point of `X`.

For `|Z| = r + 1`, the family of all sets meeting `Z` in at most one point is covering and
`r`-wise union, with minimum degree `2 ^ (n - r - 1)`. Daykin conjectured in 1978 that this is
optimal. Daykin and Frankl proved the conjecture for `r ≥ 25`, and Frankl extended this to `r ≥ 5`.
Frankl and Wang prove the case `r = 4`. The case `r = 3` remains open.

*Reference:* [arxiv/2612.09658](https://arxiv.org/abs/2612.09658)
**The Minimum Degree of Four-wise Union Families**
by *Peter Frankl and Jian Wang*
-/

@[expose] public section

namespace Arxiv.«2612.09658»

/-- A family `ℱ` of subsets of an `n`-element set is `r`-wise union if no `r` members of `ℱ`
(repetitions allowed) have union the whole set. -/
def IsWiseUnion {n : ℕ} (r : ℕ) (ℱ : Finset (Finset (Fin n))) : Prop :=
  ∀ f : Fin r → Finset (Fin n), (∀ i, f i ∈ ℱ) → ∃ x, ∀ i, x ∉ f i

/-- A family of subsets of an `n`-element set is covering if every point lies in some member. -/
def IsCovering {n : ℕ} (ℱ : Finset (Finset (Fin n))) : Prop :=
  ∀ x, ∃ F ∈ ℱ, x ∈ F

/-- The degree of a point `x` in `ℱ`: the number of members of `ℱ` that contain `x`. -/
def degree {n : ℕ} (ℱ : Finset (Finset (Fin n))) (x : Fin n) : ℕ :=
  (ℱ.filter (x ∈ ·)).card

/--
Daykin's conjecture: if `r ≥ 3`, `n ≥ r + 1`, and `ℱ` is a covering `r`-wise union family of
subsets of an `n`-element set, then some point lies in at most `2 ^ (n - r - 1)` members of `ℱ`.
-/
@[category research open, AMS 5]
theorem daykin_minimum_degree (r n : ℕ) (hr : 3 ≤ r) (hn : r + 1 ≤ n)
    (ℱ : Finset (Finset (Fin n))) (hcov : IsCovering ℱ) (hunion : IsWiseUnion r ℱ) :
    ∃ x, degree ℱ x ≤ 2 ^ (n - r - 1) := by
  sorry

/--
The case `r = 3` of Daykin's conjecture, the only case that remains open.
-/
@[category research open, AMS 5]
theorem daykin_minimum_degree.variants.three (n : ℕ) (hn : 4 ≤ n)
    (ℱ : Finset (Finset (Fin n))) (hcov : IsCovering ℱ) (hunion : IsWiseUnion 3 ℱ) :
    ∃ x, degree ℱ x ≤ 2 ^ (n - 4) := by
  sorry

/--
Daykin and Frankl proved Daykin's conjecture for `r ≥ 25`, and Frankl extended it to `r ≥ 5`.
-/
@[category research solved, AMS 5]
theorem daykin_minimum_degree.variants.five_le (r n : ℕ) (hr : 5 ≤ r) (hn : r + 1 ≤ n)
    (ℱ : Finset (Finset (Fin n))) (hcov : IsCovering ℱ) (hunion : IsWiseUnion r ℱ) :
    ∃ x, degree ℱ x ≤ 2 ^ (n - r - 1) := by
  sorry

/--
Frankl and Wang prove the case `r = 4` of Daykin's conjecture. The covering hypothesis is not
needed. The bound is sharp for every `n ≥ 5`.
-/
@[category research solved, AMS 5]
theorem daykin_minimum_degree.variants.four (n : ℕ) (hn : 5 ≤ n)
    (ℱ : Finset (Finset (Fin n))) (hunion : IsWiseUnion 4 ℱ) :
    ∃ x, degree ℱ x ≤ 2 ^ (n - 5) := by
  sorry

end Arxiv.«2612.09658»
