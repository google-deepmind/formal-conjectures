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
# Problem 16.91

by V. Tolstykh

*References:*
- [The Kourovka Notebook](https://arxiv.org/abs/1401.0300v52), Problem 16.91.
-/

@[expose] public section

namespace Kourovka.«16.91»

/-- An automorphism of $F$ is an *IA-automorphism* if it induces the identity on the
abelianization $F / [F, F]$. -/
def IsIAAutomorphism {F : Type*} [Group F] (φ : MulAut F) : Prop :=
  ∀ x : F, Group.Abelianization.of (φ x) = Group.Abelianization.of x

/-- The subgroup of IA-automorphisms of $F$. -/
def iaAutomorphisms (F : Type*) [Group F] : Subgroup (MulAut F) where
  carrier := {φ | IsIAAutomorphism φ}
  one_mem' := by
    intro x
    rfl
  mul_mem' := by
    intro φ ψ hφ hψ x
    change Group.Abelianization.of (φ (ψ x)) = Group.Abelianization.of x
    rw [hφ, hψ]
  inv_mem' := by
    intro φ hφ x
    have h := hφ (φ⁻¹ x)
    have hx : φ (φ⁻¹ x) = x := φ.apply_symm_apply x
    rw [hx] at h
    exact h.symm

/--
Let $F$ be an infinitely generated free group. Is there an IA-automorphism of $F$ whose normal
closure in $\operatorname{Aut}(F)$ is the group of all IA-automorphisms of $F$?

The answer is affirmative for every infinite rank. Nilradical's [solution and recorded
verification](https://nilradical.ai/results/kourovka-16-91/) proves that some IA-automorphism
normally generates the group of all IA-automorphisms; its pinned Lean theorem uses the same
pointwise abelianization condition.
-/
@[category research solved, question, AMS 20]
theorem kourovka_16_91 :
    ∀ (X : Type) (_ : Infinite X),
      ∃ φ : MulAut (FreeGroup X), IsIAAutomorphism φ ∧
        Subgroup.normalClosure {φ} = iaAutomorphisms (FreeGroup X) := by
  sorry

/-- The identity automorphism is an IA-automorphism. -/
@[category test, AMS 20]
theorem isIAAutomorphism_one (F : Type*) [Group F] :
    IsIAAutomorphism (1 : MulAut F) :=
  (iaAutomorphisms F).one_mem

end Kourovka.«16.91»
