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
# Problem 15.11

by V. G. Bardakov

The problem is attributed to M. Morigi.

*References:*
- [The Kourovka Notebook](https://arxiv.org/abs/1401.0300v52), Problem 15.11.
-/

@[expose] public section

namespace Kourovka.«15.11»

/-- The group of *power automorphisms* of $G$: automorphisms that map every subgroup of $G$
onto itself. -/
def powerAut (G : Type*) [Group G] : Subgroup (MulAut G) where
  carrier := {φ | ∀ H : Subgroup G, H.map φ.toMonoidHom = H}
  one_mem' := by
    intro H
    ext x
    simp
  mul_mem' := by
    intro φ ψ hφ hψ H
    change H.map (φ.toMonoidHom.comp ψ.toMonoidHom) = H
    rw [← Subgroup.map_map, hψ H, hφ H]
  inv_mem' := by
    intro φ hφ H
    ext x
    constructor
    · rintro ⟨y, hy, rfl⟩
      have hy' : y ∈ H.map φ.toMonoidHom := by rwa [hφ H]
      obtain ⟨z, hz, rfl⟩ := hy'
      simpa using hz
    · intro hx
      refine ⟨φ x, ?_, by simp⟩
      have : φ x ∈ H.map φ.toMonoidHom := ⟨x, hx, rfl⟩
      rwa [hφ H] at this

/--
(M. Morigi). Is every finite abelian $p$-group isomorphic to the group of all power
automorphisms of some group?
-/
@[category research open, question, AMS 20]
theorem kourovka_15_11 :
    ∀ (p : ℕ), p.Prime → ∀ (A : Type) [CommGroup A], Finite A → IsPGroup p A →
      ∃ (G : Type) (_ : Group G), Nonempty (powerAut G ≃* A) := by
  sorry

/-- An automorphism is a power automorphism if and only if it maps every subgroup onto
itself. -/
@[category test, AMS 20]
theorem mem_powerAut {G : Type*} [Group G] (φ : MulAut G) :
    φ ∈ powerAut G ↔ ∀ H : Subgroup G, H.map φ.toMonoidHom = H :=
  Iff.rfl

end Kourovka.«15.11»
