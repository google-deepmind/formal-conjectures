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

public import Mathlib.GroupTheory.Commutator.Basic

@[expose] public section

/-!
# Engel commutators and orderable groups

* `engelCommutator h g k`: the left-normed commutator $[h, g, \ldots, g]$ with $k$ copies of $g$;
* `IsRightOrderable G`: `G` admits a linear order invariant under right multiplication;
* `IsLinearlyOrderable G`: `G` admits a linear order invariant under left and right
  multiplication (a bi-order).

*References:*
- [The Kourovka Notebook](https://arxiv.org/abs/1401.0300v52)
-/

/--
The left-normed commutator $[h, g, \ldots, g]$ with $k$ copies of $g$, where
$[x, y] = x^{-1} y^{-1} x y$, as in the Notebook.
-/
def engelCommutator {G : Type*} [Group G] (h g : G) : ℕ → G
  | 0 => h
  | k + 1 => (engelCommutator h g k)⁻¹ * g⁻¹ * engelCommutator h g k * g

/-- The relation $\le$ is a linear order on $G$. -/
def IsLinearOrderRelation {G : Type*} (le : G → G → Prop) : Prop :=
  (∀ a, le a a) ∧ (∀ a b c, le a b → le b c → le a c) ∧
    (∀ a b, le a b → le b a → a = b) ∧ (∀ a b, le a b ∨ le b a)

/-- A group is *right-orderable* if it admits a linear order invariant under right
multiplication. -/
def IsRightOrderable (G : Type*) [Group G] : Prop :=
  ∃ le : G → G → Prop, IsLinearOrderRelation le ∧
    ∀ a b c : G, le a b → le (a * c) (b * c)

/-- A group is *linearly orderable* if it admits a linear order invariant under both left and
right multiplication. -/
def IsLinearlyOrderable (G : Type*) [Group G] : Prop :=
  ∃ le : G → G → Prop, IsLinearOrderRelation le ∧
    (∀ a b c : G, le a b → le (a * c) (b * c)) ∧
    (∀ a b c : G, le a b → le (c * a) (c * b))
