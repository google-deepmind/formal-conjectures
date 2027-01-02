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
# Problem 21.66

by E. I. Khukhro

*Reference:* [The Kourovka Notebook](https://arxiv.org/abs/1401.0300v52), Problem 21.66.

An affirmative answer is known when $(|G|, |A|) = 1$ (J. G. Thompson, even for soluble $A$),
when $A$ is cyclic (see 19.43), or when $C_G(A) = 1$ (E. C. Dade). For any non-nilpotent finite
group $A$ there are finite soluble groups $G$ of unbounded Fitting height with $C_G(A) = 1$
(S. D. Bell--B. Hartley).
-/

@[expose] public section

namespace Kourovka.«21.66»

/-- The fixed-point subgroup $C_G(A)$ of a group $A$ acting on $G$ by automorphisms. -/
def fixedPoints {G : Type*} [Group G] (A : Subgroup (MulAut G)) : Subgroup G where
  carrier := {g : G | ∀ a ∈ A, a g = g}
  mul_mem' := by
    intro x y hx hy a ha
    simp [map_mul, hx a ha, hy a ha]
  one_mem' := by
    intro a _
    simp
  inv_mem' := by
    intro x hx a ha
    simp [map_inv, hx a ha]

/--
Suppose that $A$ is a nilpotent group of automorphisms of a finite soluble group $G$. Is the
Fitting height of $G$ bounded in terms of $|A|$ and $|C_G(A)|$?
-/
@[category research open, question, AMS 20]
theorem kourovka_21_66 :
    ∃ f : ℕ → ℕ → ℕ,
      ∀ (G : Type) (_ : Group G) (_ : Finite G), Group.IsSolvable G →
        ∀ A : Subgroup (MulAut G), Group.IsNilpotent A →
          fittingHeight G ≤ f (Nat.card A) (Nat.card (fixedPoints A)) := by
  sorry

/-- The Fitting series starts at the trivial subgroup. -/
@[category test, AMS 20]
theorem fittingSeries_zero (G : Type*) [Group G] : (fittingSeries G 0).1 = ⊥ := rfl

/-- Every element is fixed by the trivial group of automorphisms. -/
@[category test, AMS 20]
theorem fixedPoints_bot (G : Type*) [Group G] : fixedPoints (⊥ : Subgroup (MulAut G)) = ⊤ := by
  ext g
  simp only [Subgroup.mem_top, iff_true]
  intro a ha
  rw [Subgroup.mem_bot] at ha
  subst ha
  rfl

/-- The identity element is fixed by every group of automorphisms. -/
@[category test, AMS 20]
theorem one_mem_fixedPoints {G : Type*} [Group G] (A : Subgroup (MulAut G)) :
    (1 : G) ∈ fixedPoints A :=
  (fixedPoints A).one_mem

end Kourovka.«21.66»
