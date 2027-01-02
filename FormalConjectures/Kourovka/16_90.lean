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
# Problem 16.90

by V. Tolstykh

*References:*
- [The Kourovka Notebook](https://arxiv.org/abs/1401.0300v52), Problem 16.90.
-/

@[expose] public section

namespace Kourovka.«16.90»

/--
Is the automorphism group of every infinitely generated free group the normal closure of a single
element?

Every free group is isomorphic to $\operatorname{FreeGroup}(X)$ for some set $X$, and it is
infinitely generated exactly when $X$ is infinite.
-/
@[category research open, question, AMS 20]
theorem kourovka_16_90.parts.i :
    ∀ (X : Type*) (_ : Infinite X),
      ∃ φ : MulAut (FreeGroup X), Subgroup.normalClosure {φ} = ⊤ := by
  sorry

/--
Is the automorphism group of every infinitely generated free group the normal closure of some
involution?

For free groups of finite rank $n \geqslant 3$, Bridson and Vogtmann showed that the automorphism
group is the normal closure of an involution permuting a basis.
-/
@[category research open, question, AMS 20]
theorem kourovka_16_90.parts.ii :
    ∀ (X : Type*) (_ : Infinite X),
      ∃ φ : MulAut (FreeGroup X), orderOf φ = 2 ∧ Subgroup.normalClosure {φ} = ⊤ := by
  sorry

/-- An affirmative answer to part (b) implies an affirmative answer to part (a). -/
@[category test, AMS 20]
theorem exists_normalGenerator_of_involution {G : Type*} [Group G]
    (h : ∃ φ : G, orderOf φ = 2 ∧ Subgroup.normalClosure {φ} = ⊤) :
    ∃ φ : G, Subgroup.normalClosure {φ} = ⊤ := by
  obtain ⟨φ, -, hφ⟩ := h
  exact ⟨φ, hφ⟩

end Kourovka.«16.90»
