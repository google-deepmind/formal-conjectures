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
# Problem 21.50

by G. Glauberman

*Reference:* [The Kourovka Notebook](https://arxiv.org/abs/1401.0300v52), Problem 21.50.

Such a characteristic subgroup is known to exist in $p$-groups for $p \geqslant 5$. For $p = 3$
there are two characteristic subgroups $K_1, K_2$ with
$T \cap G' = (T \cap H_1')(T \cap H_2')$, where $H_i = N_G(K_i)$. The group $S_4$ shows that no
such characteristic subgroup can be found in some Sylow $2$-subgroups.
-/

@[expose] public section

namespace Kourovka.«21.50»

/--
Does every nontrivial finite $3$-group $T$ have a nontrivial characteristic subgroup $C$ such
that, whenever $T$ is a Sylow $3$-subgroup of a finite group $G$, one has
$T \cap G' = T \cap H'$, where $H = N_G(C)$?

The trivial group is excluded, since it has no nontrivial characteristic subgroup.
-/
@[category research open, question, AMS 20]
theorem kourovka_21_50 :
    ∀ (T : Type) (_ : Group T) (_ : Finite T), IsPGroup 3 T → Nontrivial T →
      ∃ C : Subgroup T, C.Characteristic ∧ C ≠ ⊥ ∧
        ∀ (G : Type) (_ : Group G) (_ : Finite G) (f : T →* G), Function.Injective f →
          (∃ P : Sylow 3 G, (P : Subgroup G) = f.range) →
            f.range ⊓ commutator G =
              f.range ⊓ (commutator (Subgroup.normalizer (f '' (C : Set T)))).map
                (Subgroup.normalizer (f '' (C : Set T))).subtype := by
  sorry

/-- The centre of a group is a characteristic subgroup. -/
@[category test, AMS 20]
theorem center_characteristic (T : Type*) [Group T] :
    (Subgroup.center T).Characteristic := by
  infer_instance

/-- A nontrivial finite $3$-group has nontrivial centre. -/
@[category test, AMS 20]
theorem center_ne_bot_of_pgroup (T : Type*) [Group T] [Finite T] [Nontrivial T]
    (hT : IsPGroup 3 T) : Subgroup.center T ≠ ⊥ := by
  have : Fact (Nat.Prime 3) := ⟨by decide⟩
  exact hT.bot_lt_center.ne'

/-- The derived subgroup of an abelian group is trivial. -/
@[category test, AMS 20]
theorem commutator_eq_bot_of_comm {G : Type*} [CommGroup G] : commutator G = ⊥ := by
  change ⁅(⊤ : Subgroup G), ⊤⁆ = ⊥
  rw [Subgroup.commutator_self_eq_bot_iff]
  infer_instance

end Kourovka.«21.50»
