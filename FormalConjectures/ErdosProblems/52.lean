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
# Erdős Problem 52

*References:*
- [erdosproblems.com/52](https://www.erdosproblems.com/52)
- [ErSz83] Erdős, P. and Szemerédi, E., *On sums and products of integers*, in *Studies in Pure
  Mathematics*, 213–218, Birkhäuser, 1983.
- [Cu25] Cushman, A., *A note on the sum-product problem and the convex sumset problem*,
  [arXiv:2512.13849](https://arxiv.org/abs/2512.13849), 2025.
- [BSSZ2026] Bloom, T. F., Sawin, W., Schildkraut, C. and Zhelezov, D., *The sum-product
  conjecture is false for real numbers*, [arXiv:2605.28781](https://arxiv.org/abs/2605.28781),
  2026.
- [Al26] Althoefer, I., *Improved constant for [BSSZ2026]*, note, 2026.
- [EPF52] Erdős Problem 52 discussion thread,
  [erdosproblems.com/forum/thread/52](https://www.erdosproblems.com/forum/thread/52).
-/

@[expose] public section

open scoped Pointwise

namespace Erdos52

/--
Let $A$ be a finite set of integers. Is it true that for every $\epsilon>0$
$\max( \lvert A+A\rvert,\lvert AA\rvert)\gg_\epsilon \lvert A\rvert^{2-\epsilon}?$
-/
@[category research solved, question, AMS 11,
  formal_proof using lean4 at "https://palomar-registry.org/entry.html?id=PALOMAR-2026-12-18-000108&version=1"]
theorem erdos_52 : ∀ (ε : ℝ), 0 < ε → ε < 1 → ∃ (C : ℝ), 0 < C ∧ ∀ (A : Finset ℤ),
    (max (A + A).card (A * A).card : ℝ) ≥ C * (A.card : ℝ) ^ (2 - ε) := by
  sorry

open scoped Classical in
/-- The **sum-product exponent for the reals**: the largest `s` such that
`max |A + A| |A * A| ≫_ε |A| ^ (s - ε)` for every `ε > 0` and every finite nonempty `A ⊆ ℝ`.

This is the real analogue of `erdos_52`, which concerns finite sets of integers. -/
@[optimization_constant "84b"]
noncomputable def sumProductExponentReal : ℝ :=
  sSup {s : ℝ | ∀ ε > 0, ∃ C > 0, ∀ A : Finset ℝ, A.Nonempty →
    (max (A + A).card (A * A).card : ℝ) ≥ C * (A.card : ℝ) ^ (s - ε)}

/-- The lower bound `4 / 3 + 10 / 4407` of Cushman [Cu25]. -/
@[category research solved, AMS 11]
theorem sumProductExponentReal_lower_bound :
    (4 / 3 : ℝ) + (10 : ℝ) / 4407 ≤ sumProductExponentReal := by
  sorry

/-- The explicit upper bound `1.99999913` of Bloom–Sawin–Schildkraut–Zhelezov [BSSZ2026]. In
particular, the sum-product conjecture `C84b = 2` of Erdős–Szemerédi [ErSz83] is false for the
reals. An unverified forum note [Al26], [EPF52] claims the sharper value `1.9993`; it is not
recorded here. -/
@[category research solved, AMS 11]
theorem sumProductExponentReal_upper_bound :
    sumProductExponentReal ≤ 1.99999913 := by
  sorry

def sumProductExponentReal_eq.answer : ℝ := sorry

/-- What is the exact value of the real sum-product exponent? -/
@[category research open, question value, AMS 11]
theorem sumProductExponentReal_eq :
    sumProductExponentReal = sumProductExponentReal_eq.answer := by
  sorry

def mem_Ioc_84b.answer : ℝ := sorry

/-- How can the best known lower bound `4 / 3 + 10 / 4407` be improved? -/
@[category research open, question value, AMS 11]
theorem mem_Ioc_84b :
    mem_Ioc_84b.answer ∈ Set.Ioc ((4 / 3 : ℝ) + (10 : ℝ) / 4407) sumProductExponentReal := by
  sorry

def mem_Ico_84b.answer : ℝ := sorry

/-- How can the best known explicit upper bound `1.99999913` be improved? -/
@[category research open, question value, AMS 11]
theorem mem_Ico_84b :
    mem_Ico_84b.answer ∈ Set.Ico sumProductExponentReal 1.99999913 := by
  sorry

end Erdos52
