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
# Erdős Problem 757

*References:*
 - [erdosproblems.com/757](https://www.erdosproblems.com/757)
 - [GyLe95] Gyárfás, András and Lehel, Jenő, Linear sets with five distinct differences among any
    four elements. J. Combin. Theory Ser. B (1995), 108-118.
 - [MaTa26] Ma, Jie and Tang, Quanyu, *Largest Sidon subsets in weak Sidon sets*.
    [arXiv:2602.23282](https://arxiv.org/abs/2602.23282) (2026).
-/

@[expose] public section

open scoped Pointwise
open Filter

namespace Erdos757

/-- We say that `c` is admissible if, for any finite set `A` such that every four-element
subset `B` determines at least five positive differences, there exists a Sidon subset `S`
of size at least `c * A.ncard`. The difference condition is equivalent to
`11 ≤ (B - B).ncard`. -/
def IsAdmissible (c : ℝ) : Prop := ∀ {A : Set ℝ}, A.Finite → (∀ B ⊆ A,
  B.ncard = 4 → 11 ≤ (B - B).ncard) → ∃ S ⊆ A, IsSidon S ∧ c * A.ncard ≤ (S.ncard : ℝ)

noncomputable def erdos_757.answer : ℝ := 5 / 9

/-- What is the supremum of the set of admissible numbers?

The supremum is $5/9$: An gave a Lean proof, registered as
[PALOMAR-2026-12-22-000012](https://palomar-registry.org/entry.html?id=PALOMAR-2026-12-22-000012).
-/
@[category research solved, question value, AMS 5, formal_proof using lean4 at
  "https://palomar-registry.org/entry.html?id=PALOMAR-2026-12-22-000012"]
theorem erdos_757 :
    erdos_757.answer = sSup {c | IsAdmissible c} := by
  sorry

/-- The supremum is strictly larger than `1 / 2`, which is proved in [GyLe95].
Ma and Tang [MaTa26] subsequently improved the lower bound to $9 / 17$. -/
@[category research solved, AMS 5, formal_proof using lean4 at
  "https://palomar-registry.org/entry.html?id=PALOMAR-2026-11-30-000017"]
theorem erdos_757.variants.lowerBound : 1 / (2 : ℝ) < sSup {c | IsAdmissible c} := by
  sorry

/-- In [GyLe95], the authors also prove that the supremum is smaller than `3 / 5`.
Ma and Tang [MaTa26] subsequently improved the upper bound to $4 / 7$. -/
@[category research solved, AMS 5, formal_proof using lean4 at
  "https://palomar-registry.org/entry.html?id=PALOMAR-2026-11-30-000017"]
theorem erdos_757.variants.upperBound : sSup {c | IsAdmissible c} < 3 / (5 : ℝ) := by
  sorry

end Erdos757
