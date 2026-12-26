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
# Problem 11.111

by B. Hartley

*References:*
- [The Kourovka Notebook](https://arxiv.org/abs/1401.0300v52), Problem 11.111.
-/

@[expose] public section

namespace Kourovka.«11.111»

/-- A group is *locally finite* if every finitely generated subgroup is finite. -/
def IsLocallyFiniteGroup (G : Type*) [Group G] : Prop :=
  ∀ H : Subgroup G, H.FG → Finite H

/--
Does every infinite locally finite simple group $G$ contain a nonabelian finite simple subgroup?
-/
@[category research open, question, AMS 20]
theorem kourovka_11_111.parts.i :
    ∀ (G : Type) [Group G] [Infinite G], IsSimpleGroup G → IsLocallyFiniteGroup G →
      ∃ H : Subgroup G, Finite H ∧ IsSimpleGroup H ∧ ¬ ∀ x y : H, x * y = y * x := by
  sorry

/--
Does every infinite locally finite simple group $G$ contain an infinite tower
$H_0 < H_1 < H_2 < \cdots$ of nonabelian finite simple subgroups?
-/
@[category research open, question, AMS 20]
theorem kourovka_11_111.parts.ii :
    ∀ (G : Type) [Group G] [Infinite G], IsSimpleGroup G → IsLocallyFiniteGroup G →
      ∃ H : ℕ → Subgroup G, StrictMono H ∧
        ∀ n : ℕ, Finite (H n) ∧ IsSimpleGroup (H n) ∧
          ¬ ∀ x y : H n, x * y = y * x := by
  sorry

/-- An infinite tower of nonabelian finite simple subgroups yields a single such subgroup. -/
@[category test, AMS 20]
theorem exists_finite_simple_of_tower {G : Type*} [Group G] (H : ℕ → Subgroup G)
    (hH : ∀ n : ℕ, Finite (H n) ∧ IsSimpleGroup (H n) ∧
      ¬ ∀ x y : H n, x * y = y * x) :
    ∃ K : Subgroup G, Finite K ∧ IsSimpleGroup K ∧ ¬ ∀ x y : K, x * y = y * x := by
  exact ⟨H 0, hH 0⟩

end Kourovka.«11.111»
