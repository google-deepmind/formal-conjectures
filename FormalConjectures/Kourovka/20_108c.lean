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
# Kourovka Notebook Problem 20.108(c)

by A. Caranti

The holomorph `Hol(G)` of a group `G` is the normalizer of the subgroup of left translations in the group of all permutations of the set `G`. The multiple holomorph `NHol(G)` is the normalizer of the holomorph. Set `T(G) = NHol(G) / Hol(G)`.

Is there a finite `p`-group `G` for which the order of `T(G)` has a prime divisor not dividing `(p - 1) p`?

*Reference:* [Kourovka Notebook](https://kourovka-notebook.org/), Problem 20.108(c)
-/

@[expose] public section

namespace Kourovka.«20_108c»

/-- Left translation by `g`. -/
def leftTranslation {G : Type*} [Group G] (g : G) : Equiv.Perm G where
  toFun x := g * x
  invFun x := g⁻¹ * x
  left_inv x := by simp
  right_inv x := by simp

/-- The subgroup of left translations. -/
def leftTranslations (G : Type*) [Group G] : Subgroup (Equiv.Perm G) where
  carrier := Set.range (leftTranslation (G := G))
  mul_mem' := by
    rintro _ _ ⟨g, rfl⟩ ⟨h, rfl⟩
    refine ⟨g * h, ?_⟩
    ext x
    simp [leftTranslation, mul_assoc]
  one_mem' := by
    refine ⟨1, ?_⟩
    ext x
    simp [leftTranslation]
  inv_mem' := by
    rintro _ ⟨g, rfl⟩
    refine ⟨g⁻¹, ?_⟩
    ext x
    simp [leftTranslation]

/-- The holomorph, as the normalizer of the left translations in `Sym(G)`. -/
def holomorph (G : Type*) [Group G] : Subgroup (Equiv.Perm G) :=
  Subgroup.normalizer (leftTranslations G : Set (Equiv.Perm G))

/-- The multiple holomorph, as the normalizer of the holomorph. -/
def multipleHolomorph (G : Type*) [Group G] : Subgroup (Equiv.Perm G) :=
  Subgroup.normalizer (holomorph G : Set (Equiv.Perm G))

/--
**Kourovka Notebook Problem 20.108(c).**

There exists a finite `p`-group `G` such that `|NHol(G) / Hol(G)|` has a prime divisor not dividing `(p - 1) p`.
-/ 
@[category research open, AMS 20]
theorem kourovka_20_108c :
    ∃ (p : ℕ) (_ : p.Prime) (G : Type) (_ : Group G) (_ : Fintype G),
      IsPGroup p G ∧
        ∃ q : ℕ, q.Prime ∧
          q ∣ Nat.card (multipleHolomorph G ⧸ (holomorph G).subgroupOf (multipleHolomorph G)) ∧
          ¬ q ∣ (p - 1) * p := by
  sorry

/-- Left translation by `1` is the identity. -/
@[category test, AMS 20]
theorem leftTranslation_one : leftTranslation (G := Multiplicative (ZMod 2)) 1 = 1 := by
  ext x
  simp [leftTranslation]

/-- `2` is prime. -/
@[category test, AMS 20]
theorem two_prime : Nat.Prime 2 := by
  decide

/-- `(2 - 1) * 2 = 2`. -/
@[category test, AMS 20]
theorem two_factor : (2 - 1) * 2 = 2 := by
  decide

end Kourovka.«20_108c»
