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
# Problem 4.5

by S. I. Adian

*References:*
- [The Kourovka Notebook](https://arxiv.org/abs/1401.0300v52), Problem 4.5.
-/

@[expose] public section

namespace Kourovka.«4.5»

open GromovPolynomialGrowth Filter

/-- A finitely generated group has *exponential growth* if the growth function of some finite
generating set satisfies $\gamma(n) \geqslant c^n$ for some $c > 1$ and all sufficiently large
$n$. -/
def HasExponentialGrowth (G : Type*) [Group G] : Prop :=
  ∃ S : Set G, S.Finite ∧ Subgroup.closure S = ⊤ ∧
    ∃ c : ℝ, 1 < c ∧ ∀ᶠ n : ℕ in atTop, c ^ n ≤ (GrowthFunction S n : ℝ)

/--
(b) Is it true that an arbitrary finitely presented group has either polynomial or exponential
growth?
-/
@[category research open, question, AMS 20]
theorem kourovka_4_5 :
    ∀ (G : Type) [Group G], Group.IsFinitelyPresented G →
      HasPolynomialGrowth G ∨ HasExponentialGrowth G := by
  sorry

/-- The growth function with respect to the empty set is constantly $1$. -/
@[category test, AMS 20]
theorem growthFunction_empty (G : Type*) [Group G] (n : ℕ) :
    GrowthFunction (∅ : Set G) n = 1 := by
  have h : CayleyBall (∅ : Set G) n = {1} := by
    ext g
    constructor
    · rintro ⟨l, _, hl, rfl⟩
      have : l = [] := by
        cases l with
        | nil => rfl
        | cons a t => simpa using hl a (by simp)
      simp [this]
    · intro hg
      simp only [Set.mem_singleton_iff] at hg
      subst hg
      exact one_mem_cayleyBall _ _
  simp [GrowthFunction, h]

end Kourovka.«4.5»
