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
# Problem 20.29

by I. B. Gorshkov

*Reference:* [The Kourovka Notebook](https://arxiv.org/abs/1401.0300v52), Problem 20.29.
-/

@[expose] public section

namespace Kourovka.«20.29»

/-- The set $\operatorname{cs}(G)$ of sizes of the conjugacy classes of $G$. -/
noncomputable def conjClassSizes (G : Type) [Group G] : Set ℕ :=
  {n | ∃ g : G, n = Nat.card (ConjClasses.mk g).carrier}

/-- The conjugacy class of a central element is a singleton, so it has size $1$. -/
@[category API, AMS 20]
theorem card_carrier_mk_eq_one_of_mem_center {G : Type} [Group G] {z : G}
    (hz : z ∈ Subgroup.center G) : Nat.card (ConjClasses.mk z).carrier = 1 := by
  have hset : (ConjClasses.mk z).carrier = {z} := by
    ext a
    rw [ConjClasses.mem_carrier_iff_mk_eq, ConjClasses.mk_eq_mk_iff_isConj, Set.mem_singleton_iff]
    constructor
    · rintro ⟨c, hc⟩
      rw [SemiconjBy] at hc
      have : c * a = c * z := by rw [hc]; exact (Subgroup.mem_center_iff.mp hz c).symm
      exact mul_left_cancel this
    · rintro rfl
      exact IsConj.refl a
  rw [hset, Nat.card_unique]

/-- $1$ is a conjugacy class size of every group, since the class of the identity is $\{1\}$. -/
@[category test, AMS 20]
theorem one_mem_conjClassSizes (G : Type) [Group G] : 1 ∈ conjClassSizes G :=
  ⟨1, (card_carrier_mk_eq_one_of_mem_center (Subgroup.one_mem _)).symm⟩

/-- Every conjugacy class of a commutative group has size $1$. -/
@[category test, AMS 20]
theorem conjClassSizes_of_commGroup (G : Type) [CommGroup G] : conjClassSizes G = {1} := by
  ext n
  simp only [conjClassSizes, Set.mem_ofPred_eq, Set.mem_singleton_iff]
  constructor
  · rintro ⟨g, rfl⟩
    exact card_carrier_mk_eq_one_of_mem_center (Subgroup.mem_center_iff.mpr fun _ => mul_comm _ _)
  · rintro rfl
    exact ⟨1, (card_carrier_mk_eq_one_of_mem_center (Subgroup.one_mem _)).symm⟩

/--
Let $S$ be a non-abelian finite simple group. Is it true that for any $n \in \mathbb{N}$, if the
set of class sizes of a centreless finite group $G$ is the same as the set of class sizes of the
direct power $S^n$, then $G \cong S^n$?

This is proved for $S = \operatorname{Alt}_{25}$ in (J. Algebra Appl., 21, no. 11 (2022),
Article ID 2250226, 8 p.).
-/
@[category research open, question, AMS 20]
theorem kourovka_20_29 :
    ∀ (S : Type) (_ : Group S) (_ : Finite S), IsSimpleGroup S → (∃ a b : S, a * b ≠ b * a) →
      ∀ n : ℕ, ∀ (G : Type) (_ : Group G) (_ : Finite G), Subgroup.center G = ⊥ →
        conjClassSizes G = conjClassSizes (Fin n → S) → Nonempty (G ≃* (Fin n → S)) := by
  sorry

end Kourovka.«20.29»
