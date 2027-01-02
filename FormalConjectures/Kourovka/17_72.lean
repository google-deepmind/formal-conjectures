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
# Problem 17.72

by V. D. Mazurov

*References:*
- [The Kourovka Notebook](https://arxiv.org/abs/1401.0300v52), Problem 17.72.
- N. Yu. Makarenko and P. Shumyatsky, *Frobenius groups as groups of automorphisms*,
  Proc. Amer. Math. Soc. **138** (2010), 3425–3436.
-/

@[expose] public section

open Subgroup

namespace Kourovka.«17.72»

/-- The subgroup $C_G(B)$ of elements of $G$ fixed by every element of $B$ under the action
$\varphi$. -/
def fixedSubgroup {F G : Type*} [Group F] [Group G] (φ : F →* MulAut G) (B : Subgroup F) :
    Subgroup G where
  carrier := {g | ∀ b ∈ B, φ b g = g}
  one_mem' := by simp
  mul_mem' := by
    intro x y hx hy b hb
    simp [hx b hb, hy b hb]
  inv_mem' := by
    intro x hx b hb
    simp [hx b hb]

/--
(b) Let $AB$ be a Frobenius group with kernel $A$ and complement $B$. Suppose that $AB$ acts on a
finite group $G$ so that $GA$ is also a Frobenius group with kernel $G$ and complement $A$.
Is the exponent of $G$ bounded in terms of $|B|$ and the exponent of $C_G(B)$?

The condition on $GA$ means that $G$ is nontrivial and every nontrivial element of $A$ acts
fixed-point-freely on $G$. Part (a), on the nilpotency class, has been solved affirmatively.
-/
@[category research open, question, AMS 20]
theorem kourovka_17_72 :
    ∀ b e : ℕ, ∃ c : ℕ,
      ∀ (G : Type) (_ : Group G), Finite G → Nontrivial G →
        ∀ (F : Type) (_ : Group F), Finite F →
          ∀ A B : Subgroup F, A ⊔ B = ⊤ → IsFrobeniusPair A B →
            ∀ φ : F →* MulAut G,
              (∀ a ∈ A, a ≠ 1 → ∀ g : G, φ a g = g → g = 1) →
              Nat.card B = b → Monoid.exponent (fixedSubgroup φ B) = e →
                Monoid.exponent G ≤ c := by
  sorry

/-- Every element is fixed by the trivial subgroup. -/
@[category test, AMS 20]
theorem fixedSubgroup_bot {F G : Type*} [Group F] [Group G] (φ : F →* MulAut G) :
    fixedSubgroup φ ⊥ = ⊤ := by
  ext g
  simp [fixedSubgroup]

end Kourovka.«17.72»
