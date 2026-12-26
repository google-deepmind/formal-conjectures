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
# Problem 13.9

by V. V. Belyaev, B. Hartley

*References:*
- [The Kourovka Notebook](https://arxiv.org/abs/1401.0300v52), Problem 13.9.
-/

@[expose] public section

namespace Kourovka.«13.9»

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

/-- A group is *locally soluble* if every finitely generated subgroup is soluble. -/
def IsLocallySoluble (G : Type*) [Group G] : Prop :=
  ∀ H : Subgroup G, H.FG → Group.IsSolvable H

/-- A group is *locally nilpotent* if every finitely generated subgroup is nilpotent. -/
def IsLocallyNilpotent (G : Type*) [Group G] : Prop :=
  ∀ H : Subgroup G, H.FG → Group.IsNilpotent H

/-- A group has a finite normal series with locally nilpotent factors if there is a chain
$1 = S_0 \le S_1 \le \cdots \le S_n = G$ of normal subgroups of $G$ such that each quotient
$S_{i+1}/S_i$ is locally nilpotent. -/
def HasFiniteNormalLocallyNilpotentSeries (G : Type*) [Group G] : Prop :=
  ∃ (n : ℕ) (S : Fin (n + 1) → Subgroup G),
    S 0 = ⊥ ∧ S (Fin.last n) = ⊤ ∧ (∀ i, (S i).Normal) ∧
    ∀ i : Fin n, S i.castSucc ≤ S i.succ ∧
      ∃ hN : ((S i.castSucc).subgroupOf (S i.succ)).Normal,
        haveI := hN
        IsLocallyNilpotent ((S i.succ) ⧸ (S i.castSucc).subgroupOf (S i.succ))

/--
Is it true that a locally soluble periodic group containing a finite nilpotent subgroup with
Chernikov centralizer has a finite normal series with locally nilpotent factors?
-/
@[category research open, question, AMS 20]
theorem kourovka_13_9 :
    ∀ (G : Type) [Group G], IsMulTorsion G → IsLocallySoluble G →
      (∃ H : Subgroup G, Finite H ∧ Group.IsNilpotent H ∧
        IsChernikov (Subgroup.centralizer (H : Set G))) →
      HasFiniteNormalLocallyNilpotentSeries G := by
  sorry

/-- Every trivial group has a finite normal series with locally nilpotent factors. -/
@[category test, AMS 20]
theorem hasFiniteNormalLocallyNilpotentSeries_of_subsingleton (G : Type*) [Group G]
    [Subsingleton G] : HasFiniteNormalLocallyNilpotentSeries G := by
  refine ⟨0, fun _ => ⊥, rfl, ?_, ?_, ?_⟩
  · exact Subsingleton.elim _ _
  · intro i
    infer_instance
  · intro i
    exact Fin.elim0 i

end Kourovka.«13.9»
