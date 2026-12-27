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

public import Mathlib.GroupTheory.PGroup
public import Mathlib.GroupTheory.QuotientGroup.Basic

@[expose] public section

/-!
# $p$-soluble groups

A finite group is *$p$-soluble* if it has a normal series each of whose factors is either a
$p$-group or a $p'$-group.

*References:*
- [The Kourovka Notebook](https://arxiv.org/abs/1401.0300v52)
-/

/--
$K$ is a subgroup of $L$, normal in $L$, and the quotient $L/K$ satisfies $P$.
-/
def FactorSatisfies {G : Type} [Group G] (P : ∀ (Q : Type) [Group Q], Prop)
    (K L : Subgroup G) : Prop :=
  K ≤ L ∧ ∃ _ : (K.subgroupOf L).Normal, P (L ⧸ K.subgroupOf L)

/--
A finite group is *$p$-soluble* if it has a normal series each of whose factors is either a
$p$-group or a $p'$-group.
-/
def IsPSoluble (p : ℕ) (G : Type) [Group G] : Prop :=
  ∃ n : ℕ, ∃ S : Fin (n + 1) → Subgroup G,
    S 0 = ⊥ ∧ S (Fin.last n) = ⊤ ∧ (∀ i, (S i).Normal) ∧
      ∀ i : Fin n, FactorSatisfies
        (fun Q _ => IsPGroup p Q ∨ Nat.Coprime p (Nat.card Q)) (S i.castSucc) (S i.succ)
