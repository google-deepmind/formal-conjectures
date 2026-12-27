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
# Mathoverflow 214693: Is the splitting field of all trinomials algebraically closed?

A polynomial $T(X) \in \mathbb{Q}[X]$ is a trinomial if $T(X) = AX^n + BX^m + C$ for some
$A, B, C \in \mathbb{Q}$ and some $n \geq m$. Let $L$ be the splitting field over $\mathbb{Q}$
of all trinomials. Is $L$ algebraically closed?

*References:*
- [mathoverflow/214693](https://mathoverflow.net/questions/214693)
-/

@[expose] public section

namespace Mathoverflow214693

open Polynomial

/-- A nonzero rational polynomial is a trinomial if it has the form $AX^n + BX^m + C$ with
$n \geq m$. The zero polynomial is excluded, since otherwise every algebraic number would be
counted as a root. -/
def IsTrinomial (T : ℚ[X]) : Prop :=
  T ≠ 0 ∧ ∃ A B D : ℚ, ∃ n m : ℕ, m ≤ n ∧ T = C A * X ^ n + C B * X ^ m + C D

/-- The roots in $\overline{\mathbb{Q}}$ of all trinomials. -/
def trinomialRoots : Set (AlgebraicClosure ℚ) :=
  {x | ∃ T : ℚ[X], IsTrinomial T ∧ aeval x T = 0}

/-- The splitting field $L$ over $\mathbb{Q}$ of all trinomials. -/
noncomputable def trinomialSplittingField : IntermediateField ℚ (AlgebraicClosure ℚ) :=
  IntermediateField.adjoin ℚ trinomialRoots

/-- Is the splitting field over $\mathbb{Q}$ of all trinomials algebraically closed? -/
@[category research open, question, AMS 11 12]
theorem mathoverflow_214693 : IsAlgClosed trinomialSplittingField := by
  sorry

end Mathoverflow214693
