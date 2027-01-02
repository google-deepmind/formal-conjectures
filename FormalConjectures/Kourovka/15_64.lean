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
# Problem 15.64

by P. M. Neumann

*References:*
- [The Kourovka Notebook](https://arxiv.org/abs/1401.0300v52), Problem 15.64.
-/

@[expose] public section

namespace Kourovka.«15.64»

/-- Two actions of $G$ on a group $X$ by automorphisms are equivalent if one is obtained from the
other by conjugation with a fixed automorphism of $X$. -/
def actionSetoid (G X : Type*) [Group G] [Group X] : Setoid (G →* MulAut X) where
  r f g := ∃ a : MulAut X, ∀ x : G, g x = a * f x * a⁻¹
  iseqv := {
    refl := fun f => ⟨1, by simp⟩
    symm := by
      rintro f g ⟨a, ha⟩
      refine ⟨a⁻¹, fun x => ?_⟩
      rw [ha x]
      group
    trans := by
      rintro f g h ⟨a, ha⟩ ⟨b, hb⟩
      refine ⟨b * a, fun x => ?_⟩
      rw [hb x, ha x]
      group
  }

/-- The number $r(G; X)$ of inequivalent actions of $G$ on the group $X$. -/
noncomputable def numActions (G X : Type*) [Group G] [Group X] : ℕ :=
  Nat.card (Quotient (actionSetoid G X))

/--
For a fixed finite group $G$, let $r_G(n)$ be the maximum of $r(G; X)$ over finite groups $X$ of
order $n$. Is $r_G(n)$ bounded by a function of $lambda(n)$, the number of prime factors of $n$
counted with multiplicity?

Bounding the maximum over all groups of order $n$ is equivalent to bounding $r(G; X)$ for every
finite group $X$ of that order. The bounding function may depend on the fixed group $G$.
-/
@[category research open, question, AMS 20]
theorem kourovka_15_64 :
    ∀ (G : Type) [Group G], Finite G →
      ∃ f : ℕ → ℕ, ∀ (X : Type) [Group X], Finite X →
        numActions G X ≤ f (ArithmeticFunction.cardFactors (Nat.card X)) := by
  sorry

/-- There is at least one equivalence class of actions, namely that of the trivial action. -/
@[category test, AMS 20]
theorem numActions_pos (G X : Type*) [Group G] [Group X] [Finite G] [Finite X] :
    0 < numActions G X := by
  have : Finite (MulAut X) :=
    Finite.of_injective (fun a : MulAut X => (a : X → X)) (fun a b h => MulEquiv.ext (congrFun h))
  have : Finite (G →* MulAut X) :=
    Finite.of_injective (fun f : G →* MulAut X => (f : G → MulAut X))
      (fun a b h => MonoidHom.ext (congrFun h))
  have : Nonempty (Quotient (actionSetoid G X)) := ⟨Quotient.mk _ 1⟩
  exact Nat.card_pos

end Kourovka.«15.64»
