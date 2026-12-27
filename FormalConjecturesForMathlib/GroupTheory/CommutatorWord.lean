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
# Commutator expressions (outer commutator words)

A commutator expression in variables indexed by a type `α` is either a variable, or the
commutator of two commutator expressions. This file records the variables occurring in an
expression, its value under an assignment of group elements, and the set of its values in a group.

Restrictions such as multilinearity, or excluding single-variable expressions, are imposed by the
statements that use these expressions.

*References:*
- [The Kourovka Notebook](https://arxiv.org/abs/1401.0300v52)
-/

/--
A *commutator expression* in the variables `α`: either a variable, or the commutator
of two commutator expressions.
-/
inductive CommExpr (α : Type*) where
  /-- A variable. -/
  | var : α → CommExpr α
  /-- The commutator $[u, v]$ of two commutator expressions. -/
  | comm : CommExpr α → CommExpr α → CommExpr α

namespace CommExpr

/-- The list of variables occurring in a commutator expression. -/
def vars {α : Type*} : CommExpr α → List α
  | .var a => [a]
  | .comm u v => vars u ++ vars v

/-- The value of a commutator expression under an assignment of group elements to variables,
using the commutator $[x, y] = x^{-1} y^{-1} x y$. -/
def eval {α G : Type*} [Group G] : CommExpr α → (α → G) → G
  | .var a, v => v a
  | .comm u w, v => (eval u v)⁻¹ * (eval w v)⁻¹ * eval u v * eval w v

end CommExpr

/-- The set of $w$-values in $G$, for a commutator expression $w$. -/
def wordValues {α G : Type*} [Group G] (w : CommExpr α) : Set G :=
  {g | ∃ v : α → G, w.eval v = g}
