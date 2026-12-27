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
# Problem 17.87

by R. Mikhailov

*References:*
- [The Kourovka Notebook](https://arxiv.org/abs/1401.0300v52), Problem 17.87.
- [Wikipedia: Schur multiplier](https://en.wikipedia.org/wiki/Schur_multiplier).
-/

@[expose] public section

namespace Kourovka.«17.87»

open GromovPolynomialGrowth Filter

/-- A finitely generated group has *exponential growth* if the growth function of some
(equivalently, every) finite generating set satisfies $\gamma(n) \ge c^n$ for some $c > 1$ and
all sufficiently large $n$. -/
def HasExponentialGrowth (G : Type*) [Group G] : Prop :=
  ∃ S : Set G, S.Finite ∧ Subgroup.closure S = ⊤ ∧
    ∃ c : ℝ, 1 < c ∧ ∀ᶠ n : ℕ in atTop, c ^ n ≤ (GrowthFunction S n : ℝ)

/-- A finitely generated group has *intermediate growth* if its growth is neither polynomial nor
exponential. -/
def HasIntermediateGrowth (G : Type*) [Group G] : Prop :=
  Group.FG G ∧ ¬ HasPolynomialGrowth G ∧ ¬ HasExponentialGrowth G

/-- The Schur multiplier of $G$, that is, the second integral homology group
$H_2(G, \mathbb{Z})$. -/
noncomputable abbrev schurMultiplier (G : Type) [Group G] :=
  groupHomology (Rep.trivial ℤ G ℤ) 2

/--
Does there exist a group of intermediate growth with finitely generated Schur multiplier?

The original problem asks to construct such a group; here this is stated as the corresponding
existence question.

This was answered affirmatively by Theorem 1 of [Ozols's
preprint](https://hexagonmath.org/2612.09005v1), which constructs the universal central extension of
a finitely generated perfect group of intermediate growth; the extension still has intermediate
growth and has trivial Schur multiplier.
-/
@[category research solved, question, AMS 20]
theorem kourovka_17_87 :
    ∃ (G : Type) (_ : Group G), HasIntermediateGrowth G ∧
      AddGroup.FG (schurMultiplier G) := by
  sorry

/-- A group of intermediate growth is infinite. -/
@[category test, AMS 20]
theorem infinite_of_hasIntermediateGrowth (G : Type*) [Group G]
    (h : HasIntermediateGrowth G) : Infinite G := by
  rw [← not_finite_iff_infinite]
  intro hfin
  apply h.2.1
  refine ⟨Set.univ, Set.finite_univ, Subgroup.closure_univ, (Nat.card G : ℝ) + 1, 0,
    by positivity, ?_⟩
  intro n _
  have hle : GrowthFunction (Set.univ : Set G) n ≤ Nat.card G :=
    Set.ncard_le_card _
  simp only [pow_zero, mul_one]
  have : (GrowthFunction (Set.univ : Set G) n : ℝ) ≤ (Nat.card G : ℝ) := by
    exact_mod_cast hle
  linarith

end Kourovka.«17.87»
