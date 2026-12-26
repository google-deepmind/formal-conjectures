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
# Problem 13.27

by L. S. Kazarin

*References:*
- [The Kourovka Notebook](https://arxiv.org/abs/1401.0300v52), Problem 13.27.
-/

@[expose] public section

namespace Kourovka.«13.27»

open scoped Pointwise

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

/-- A group is *polycyclic* if it has a finite series of subgroups
$1 = S_0 \le S_1 \le \cdots \le S_n = G$ such that each $S_i$ is normal in $S_{i+1}$ and
the quotient $S_{i+1}/S_i$ is cyclic. -/
def IsPolycyclic (G : Type*) [Group G] : Prop :=
  ∃ (n : ℕ) (S : Fin (n + 1) → Subgroup G),
    S 0 = ⊥ ∧ S (Fin.last n) = ⊤ ∧
    ∀ i : Fin n, S i.castSucc ≤ S i.succ ∧
      ∃ hN : ((S i.castSucc).subgroupOf (S i.succ)).Normal,
        haveI := hN
        IsCyclic ((S i.succ) ⧸ (S i.castSucc).subgroupOf (S i.succ))

/-- A group is *almost polycyclic* if it has a polycyclic subgroup of finite index. -/
def IsAlmostPolycyclic (G : Type*) [Group G] : Prop :=
  ∃ H : Subgroup G, H.FiniteIndex ∧ IsPolycyclic H

/--
(B. Amberg). Suppose that $G = AB = AC = BC$ for a group $G$ and its subgroups $A$, $B$, $C$.
Is $G$ a Chernikov group if $A$, $B$, $C$ are Chernikov groups?
-/
@[category research open, question, AMS 20]
theorem kourovka_13_27.parts.i :
    ∀ (G : Type) [Group G] (A B C : Subgroup G),
      (A : Set G) * (B : Set G) = Set.univ →
      (A : Set G) * (C : Set G) = Set.univ →
      (B : Set G) * (C : Set G) = Set.univ →
      IsChernikov A → IsChernikov B → IsChernikov C → IsChernikov G := by
  sorry

/--
(B. Amberg). Suppose that $G = AB = AC = BC$ for a group $G$ and its subgroups $A$, $B$, $C$.
Is $G$ almost polycyclic if $A$, $B$, $C$ are almost polycyclic?
-/
@[category research open, question, AMS 20]
theorem kourovka_13_27.parts.ii :
    ∀ (G : Type) [Group G] (A B C : Subgroup G),
      (A : Set G) * (B : Set G) = Set.univ →
      (A : Set G) * (C : Set G) = Set.univ →
      (B : Set G) * (C : Set G) = Set.univ →
      IsAlmostPolycyclic A → IsAlmostPolycyclic B → IsAlmostPolycyclic C →
      IsAlmostPolycyclic G := by
  sorry

/-- Every trivial group is almost polycyclic. -/
@[category test, AMS 20]
theorem isAlmostPolycyclic_of_subsingleton (G : Type*) [Group G] [Subsingleton G] :
    IsAlmostPolycyclic G := by
  refine ⟨⊤, inferInstance, 0, fun _ => ⊥, rfl, ?_, ?_⟩
  · exact Subsingleton.elim _ _
  · intro i
    exact Fin.elim0 i

end Kourovka.«13.27»
