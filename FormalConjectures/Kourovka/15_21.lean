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
# Problem 15.21

by V. V. Belyaev

The problem is attributed to B. Hartley.

*References:*
- [The Kourovka Notebook](https://arxiv.org/abs/1401.0300v52), Problems 15.20 and 15.21.
-/

@[expose] public section

namespace Kourovka.«15.21»

/-- A permutation group is *barely transitive* if it is infinite and transitive and every proper
subgroup has only finite orbits (Problem 15.20). -/
def IsBarelyTransitive {Ω : Type*} (G : Subgroup (Equiv.Perm Ω)) : Prop :=
  Infinite G ∧ MulAction.IsPretransitive G Ω ∧
    ∀ H : Subgroup G, H ≠ ⊤ → ∀ x : Ω, (MulAction.orbit H x).Finite

/--
(B. Hartley). Does there exist a torsion-free barely transitive group?

A permutation group is represented as a subgroup of the group of all permutations of a set, so
the action is faithful. Torsion-freeness means that the identity is the only element of finite
order.
-/
@[category research open, question, AMS 20]
theorem kourovka_15_21 :
    ∃ (Ω : Type) (G : Subgroup (Equiv.Perm Ω)),
      IsBarelyTransitive G ∧ Monoid.IsTorsionFree G := by
  sorry

/-- The orbits of the trivial subgroup of a barely transitive group are finite. -/
@[category test, AMS 20]
theorem orbit_bot_finite {Ω : Type*} {G : Subgroup (Equiv.Perm Ω)}
    (hG : IsBarelyTransitive G) (x : Ω) :
    (MulAction.orbit (⊥ : Subgroup G) x).Finite := by
  have : Infinite G := hG.1
  exact hG.2.2 ⊥ bot_ne_top x

end Kourovka.«15.21»
