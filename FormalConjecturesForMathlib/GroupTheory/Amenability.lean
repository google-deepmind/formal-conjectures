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

public import Mathlib.Algebra.Group.Pointwise.Set.Basic
public import Mathlib.Basic.Real.Basic
import Mathlib.Tactic.Linarith
public import Mathlib.GroupTheory.GroupAction.Basic

@[expose] public section

/-!
# Amenability of discrete groups

A (discrete) group is *amenable* if it admits a left-invariant mean: a finitely additive
probability set function on all of its subsets that is invariant under left multiplication.

*References:*
- [The Kourovka Notebook](https://arxiv.org/abs/1401.0300v52)
-/

open scoped Pointwise

/-- A mean on `X` is a finitely additive probability set function defined on every subset. -/
def IsMean {X : Type*} (μ : Set X → ℝ) : Prop :=
  μ Set.univ = 1 ∧ (∀ A, 0 ≤ μ A) ∧
    ∀ A B, Disjoint A B → μ (A ∪ B) = μ A + μ B

/--
A (discrete) group $G$ is amenable if it admits a left-invariant mean: a finitely additive
probability set function $\mu$ on all subsets of $G$ with $\mu(gA) = \mu(A)$ for all $g$ and $A$.
-/
def IsAmenable (G : Type*) [Group G] : Prop :=
  ∃ μ : Set G → ℝ, IsMean μ ∧ ∀ (g : G) (A : Set G), μ ((g • ·) '' A) = μ A
