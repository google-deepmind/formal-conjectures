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
# Problem 15.74

by P. P. Pálfy

*References:*
- [The Kourovka Notebook](https://arxiv.org/abs/1401.0300v52), Problem 15.74.
-/

@[expose] public section

namespace Kourovka.«15.74»

/-- The lattice of normal subgroups of $G$ embeds into the subgroup lattice of an abelian group:
there is an abelian group $A$ and a map from the normal subgroups of $G$ to the subgroups of $A$
that is injective and preserves binary joins and meets. The normal subgroups of $G$ form a
sublattice of the subgroup lattice of $G$. -/
def NormalLatticeEmbedsIntoAbelian (G : Type*) [Group G] : Prop :=
  ∃ (A : Type) (_ : CommGroup A) (f : {N : Subgroup G // N.Normal} → Subgroup A),
    Function.Injective f ∧
    (∀ (H K L : {N : Subgroup G // N.Normal}),
      L.1 = H.1 ⊔ K.1 → f L = f H ⊔ f K) ∧
    (∀ (H K L : {N : Subgroup G // N.Normal}),
      L.1 = H.1 ⊓ K.1 → f L = f H ⊓ f K)

/--
For every prime $p$ find a finite $p$-group of nilpotence class $p$ such that its lattice of
normal subgroups cannot be embedded into the subgroup lattice of any abelian group.
(Solved for $p = 2, 3$.)

We state the existence question for the remaining primes $p \geqslant 5$.
-/
@[category research open, question, AMS 6 20]
theorem kourovka_15_74 :
    ∀ p : ℕ, p.Prime → 5 ≤ p →
      ∃ (G : Type) (_ : Group G), Finite G ∧ IsPGroup p G ∧
        Group.nilpotencyClass G = p ∧ ¬ NormalLatticeEmbedsIntoAbelian G := by
  sorry

/-- The lattice of normal subgroups of an abelian group embeds into the subgroup lattice of an
abelian group. -/
@[category test, AMS 20]
theorem normalLatticeEmbedsIntoAbelian_of_commGroup (G : Type) [CommGroup G] :
    NormalLatticeEmbedsIntoAbelian G := by
  refine ⟨G, inferInstance, Subtype.val, Subtype.val_injective, ?_, ?_⟩
  · intro H K L h
    exact h
  · intro H K L h
    exact h

end Kourovka.«15.74»
