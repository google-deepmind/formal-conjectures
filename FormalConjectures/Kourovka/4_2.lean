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
# Problem 4.2

by S. I. Adian

*References:*
- [The Kourovka Notebook](https://arxiv.org/abs/1401.0300v52), Problem 4.2.
-/

@[expose] public section

namespace Kourovka.«4.2»

/--
(a) Find an infinite finitely generated group of exponent $< 100$.

The exponent is required to be positive: Mathlib assigns exponent $0$ to groups of unbounded
exponent.
-/
@[category research open, question, AMS 20]
theorem kourovka_4_2.parts.i :
    ∃ (G : Type) (_ : Group G), Infinite G ∧ Group.FG G ∧
      0 < Monoid.exponent G ∧ Monoid.exponent G < 100 := by
  sorry

/-- (b) Do there exist infinite finitely generated groups of exponent $5$? -/
@[category research open, question, AMS 20]
theorem kourovka_4_2.parts.ii :
    ∃ (G : Type) (_ : Group G), Infinite G ∧ Group.FG G ∧ Monoid.exponent G = 5 := by
  sorry

/-- An affirmative answer to (b) implies an affirmative answer to (a). -/
@[category test, AMS 20]
theorem exponent_five_implies (G : Type) [Group G] (h : Monoid.exponent G = 5) :
    0 < Monoid.exponent G ∧ Monoid.exponent G < 100 := by
  omega

end Kourovka.«4.2»
