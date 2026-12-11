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
# Quasi-ordinarization transform of a numerical semigroup

*Reference:* [arXiv:2012.05075](https://arxiv.org/abs/2012.05075)
**Quasi-ordinarization transform of a numerical semigroup**
by *Maria Bras-Amorós, Hebert Pérez-Rosés, José Miguel Serradilla-Merinero*
-/

@[expose] public section

namespace Arxiv.«2012.05075»

/-- The genus of a numerical semigroup `S`: the number of positive integers not in `S`. -/
noncomputable def genus (S : AddSubmonoid ℕ) : ℕ := ((S : Set ℕ)ᶜ).ncard

/-- The number `n_g` of numerical semigroups of genus `g`. -/
noncomputable def numSemigroups (g : ℕ) : ℕ :=
  {S : AddSubmonoid ℕ | S.IsNumericalSemigroup ∧ genus S = g}.ncard

/-- **Bras-Amorós conjecture** in the strict form stated in the cited paper (p. 2). For `g > 2`,
the number of numerical semigroups of genus `g` is strictly greater than the sum of the numbers for
genus `g - 1` and `g - 2`. At `g = 2` equality holds, since `n₂ = 2 = n₁ + n₀`. -/
@[category research open, AMS 20 11]
theorem numSemigroups_fibonacci_lt (g : ℕ) (hg : 2 < g) :
    numSemigroups (g - 1) + numSemigroups (g - 2) < numSemigroups g := by
  sorry

/-- **Bras-Amorós conjecture, weak form.** The number of numerical semigroups of genus `g` is
nondecreasing in `g`. This follows from the strict Fibonacci-type inequality above. -/
@[category research open, AMS 20 11]
theorem numSemigroups_mono : Monotone numSemigroups := by
  sorry

end Arxiv.«2012.05075»
