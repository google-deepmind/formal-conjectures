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

public import Mathlib
public import FormalConjecturesUtil.Attributes.Basic
public meta import FormalConjecturesUtil.Attributes.AMS

@[expose] public section

/-!
# Prüfer and Chernikov groups

This file defines Prüfer $p$-groups (`IsPruferGroup`) as unions of ascending chains of cyclic
subgroups of orders $p^0, p^1, p^2, \ldots$, and Chernikov groups (`IsChernikov`) as groups with a
normal subgroup of finite index that is a direct product of finitely many Prüfer groups. It also
records that every finite group is a Chernikov group (`isChernikov_of_finite`).

*References:*
- [The Kourovka Notebook](https://arxiv.org/abs/1401.0300v52)
-/

/-- A group is a *Prüfer $p$-group* (quasicyclic $p$-group) if it is the union of an ascending
chain of cyclic subgroups of orders $p^0, p^1, p^2, \ldots$. -/
def IsPruferGroup (p : ℕ) (P : Type) [Group P] : Prop :=
  p.Prime ∧ ∃ C : ℕ → Subgroup P,
    (∀ n, C n ≤ C (n + 1)) ∧
    (∀ n, IsCyclic (C n) ∧ Nat.card (C n) = p ^ n) ∧
    ∀ x : P, ∃ n, x ∈ C n

/-- A group is a *Chernikov group* if it has a normal subgroup of finite index that is a direct
product of finitely many Prüfer groups. -/
def IsChernikov (G : Type) [Group G] : Prop :=
  ∃ H : Subgroup G, H.Normal ∧ H.FiniteIndex ∧
    ∃ (n : ℕ) (P : Fin n → Type) (_ : ∀ i, Group (P i)),
      (∀ i, ∃ p, IsPruferGroup p (P i)) ∧ Nonempty (H ≃* ((i : Fin n) → P i))

/-- Every finite group is a Chernikov group. -/
@[category test, AMS 20]
theorem isChernikov_of_finite (G : Type) [Group G] [Finite G] : IsChernikov G := by
  refine ⟨⊥, inferInstance, inferInstance, 0, fun _ => PUnit.{1}, fun _ => inferInstance,
    fun i => Fin.elim0 i, ?_⟩
  refine ⟨MulEquiv.ofBijective (1 : (⊥ : Subgroup G) →* ((i : Fin 0) → PUnit.{1})) ?_⟩
  constructor
  · intro x y _
    exact Subsingleton.elim _ _
  · intro y
    exact ⟨1, funext fun i => Fin.elim0 i⟩
