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
# Problem 11.73

by A. Yu. Olshanskii

*References:*
- [The Kourovka Notebook](https://arxiv.org/abs/1401.0300v52), Problem 11.73.
-/

@[expose] public section

namespace Kourovka.«11.73»

/-- A group *satisfies a nontrivial identity* if some nontrivial word `w` in the free group on
countably many generators evaluates to $1$ under every assignment of values in the group. -/
def SatisfiesNontrivialIdentity (G : Type*) [Group G] : Prop :=
  ∃ w : FreeGroup ℕ, w ≠ 1 ∧ ∀ v : ℕ → G, FreeGroup.lift v w = 1

/--
Is every finitely presented relatively free group virtually nilpotent?
That is, does it contain a nilpotent subgroup of finite index?

The question is restricted to relatively free groups in a proper variety, expressed by requiring
that $G$ satisfy a nontrivial identity. Without this restriction the statement fails for the
absolutely free group on two generators, which is relatively free and finitely presented, while
every subgroup of finite index is free of rank at least $2$ by Schreier's formula and hence has
trivial centre, so is not nilpotent.
-/
@[category research open, question, AMS 20]
theorem kourovka_11_73 :
    ∀ (G : Type) [Group G], IsRelativelyFree G → SatisfiesNontrivialIdentity G →
      Group.IsFinitelyPresented G →
      ∃ H : Subgroup G, H.FiniteIndex ∧ Group.IsNilpotent H := by
  sorry

/-- Every abelian group satisfies a nontrivial identity, namely $xyx^{-1}y^{-1} = 1$. -/
@[category test, AMS 20]
theorem satisfiesNontrivialIdentity_of_commGroup (G : Type*) [CommGroup G] :
    SatisfiesNontrivialIdentity G := by
  refine ⟨FreeGroup.of 0 * FreeGroup.of 1 * (FreeGroup.of 0)⁻¹ * (FreeGroup.of 1)⁻¹, ?_, ?_⟩
  · intro h
    have := congrArg (FreeGroup.lift fun n : ℕ => if n = 0 then Equiv.swap (0 : Fin 3) 1
      else Equiv.swap (1 : Fin 3) 2) h
    simp [FreeGroup.lift_apply_of] at this
    exact absurd this (by decide)
  · intro v
    simp [mul_comm]

end Kourovka.«11.73»
