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
# Problem 9.9

by R. I. Grigorchuk

*References:*
- [The Kourovka Notebook](https://arxiv.org/abs/1401.0300v52), Problem 9.9.
-/

@[expose] public section

namespace Kourovka.«9.9»

/-- A group is nilpotent-by-finite if it has a normal nilpotent subgroup of finite index. -/
def IsNilpotentByFinite (G : Type*) [Group G] : Prop :=
  ∃ N : Subgroup G, N.Normal ∧ Group.IsNilpotent N ∧ N.FiniteIndex

/--
Does there exist a finitely generated group which is not nilpotent-by-finite and whose growth
function has as a majorant a function of the form $c^{\sqrt{n}}$, where $c$ is a constant
greater than $1$?
-/
@[category research open, question, AMS 20]
theorem kourovka_9_9 :
    ∃ (G : Type) (_ : Group G) (S : Set G), S.Finite ∧ Subgroup.closure S = ⊤ ∧
      ¬ IsNilpotentByFinite G ∧
      ∃ c : ℝ, 1 < c ∧ ∀ n : ℕ,
        (GromovPolynomialGrowth.GrowthFunction S n : ℝ) ≤ c ^ Real.sqrt (n : ℝ) := by
  sorry

/-- Every nilpotent group is nilpotent-by-finite. -/
@[category test, AMS 20]
theorem isNilpotentByFinite_of_isNilpotent (G : Type*) [Group G] [Group.IsNilpotent G] :
    IsNilpotentByFinite G := by
  refine ⟨⊤, inferInstance, ?_, inferInstance⟩
  exact Group.nilpotent_of_mulEquiv (Subgroup.topEquiv (G := G)).symm

end Kourovka.«9.9»
