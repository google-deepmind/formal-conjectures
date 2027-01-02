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
# Problem 9.7

by R. I. Grigorchuk

*References:*
- [The Kourovka Notebook](https://arxiv.org/abs/1401.0300v52), Problem 9.7.
-/

@[expose] public section

namespace Kourovka.«9.7»

open scoped Pointwise

/-- A mean on $X$ is a finitely additive probability set function defined on every subset. -/
def IsMean {X : Type*} (μ : Set X → ℝ) : Prop :=
  μ Set.univ = 1 ∧ (∀ A, 0 ≤ μ A) ∧
    ∀ A B, Disjoint A B → μ (A ∪ B) = μ A + μ B

/-- A discrete group $G$ is amenable if it admits a left-invariant mean. -/
def IsAmenable (G : Type*) [Group G] : Prop :=
  ∃ μ : Set G → ℝ, IsMean μ ∧ ∀ (g : G) (A : Set G), μ ((g • ·) '' A) = μ A

/--
(A. M. Stëpin). Does there exist an infinite finitely generated amenable group of bounded
exponent?
-/
@[category research open, question, AMS 20 43]
theorem kourovka_9_7 :
    ∃ (G : Type) (_ : Group G), Infinite G ∧ Group.FG G ∧ IsAmenable G ∧
      Monoid.ExponentExists G := by
  sorry

/-- Every mean assigns measure zero to the empty set. -/
@[category test, AMS 20]
theorem mean_empty {X : Type*} (μ : Set X → ℝ) (h : IsMean μ) : μ ∅ = 0 := by
  have := h.2.2 ∅ ∅ (by simp)
  simp only [Set.union_empty] at this
  linarith

end Kourovka.«9.7»
