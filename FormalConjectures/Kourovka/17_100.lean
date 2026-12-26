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
# Problem 17.100

by V. Pannone

*Reference:* [The Kourovka Notebook](https://arxiv.org/abs/1401.0300v52), Problem 17.100.
-/

@[expose] public section

namespace Kourovka.«17.100»

/--
Conjecture: a finite group is not simple if it has an irreducible complex character of odd degree
vanishing on a conjugacy class of odd length.

If true, this implies the solvability of groups of odd order, so a proof independent of the
classification of finite simple groups is of special interest. Since a character is constant on
conjugacy classes, vanishing at one element is equivalent to vanishing on its whole class.
-/
@[category research open, question, AMS 20]
theorem kourovka_17_100 :
    ∀ (G : Type) (_ : Group G), Finite G →
      ∀ (V : Type) (_ : AddCommGroup V) (_ : Module ℂ V) (ρ : Representation ℂ G V),
        ρ.IsIrreducible → Odd (Module.finrank ℂ V) →
          ∀ g : G, Odd (Nat.card (conjugatesOf g)) → ρ.character g = 0 →
            ¬ IsSimpleGroup G := by
  sorry

/-- The conjugacy class of the identity has odd length. -/
@[category test, AMS 20]
theorem odd_card_conjugatesOf_one (G : Type*) [Group G] :
    Odd (Nat.card (conjugatesOf (1 : G))) := by
  have h : conjugatesOf (1 : G) = {1} := by
    ext x
    simp only [conjugatesOf, Set.mem_ofPred_eq, Set.mem_singleton_iff, isConj_one_right]
  simp [h]

end Kourovka.«17.100»
