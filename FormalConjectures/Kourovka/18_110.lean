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
# Problem 18.110

by E. I. Khukhro, P. Shumyatsky

*References:*
- [The Kourovka Notebook](https://arxiv.org/abs/1401.0300v52), Problem 18.110.
- E. I. Khukhro and P. Shumyatsky, *Nonsoluble and non-$p$-soluble length of finite groups*,
  [arXiv:1310.2434](https://arxiv.org/abs/1310.2434).
-/

@[expose] public section

namespace Kourovka.«18.110»

/-- A class of groups, represented by a predicate on groups. -/
abbrev GroupClass := ∀ (G : Type) [Group G], Prop

/--
$K$ is a subgroup of $L$, normal in $L$, and the quotient $L/K$ satisfies $P$.
-/
def FactorSatisfies {G : Type} [Group G] (P : GroupClass) (K L : Subgroup G) : Prop :=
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

/--
$G$ is a nonempty finite direct product of nonabelian simple groups, each of order divisible
by $p$.
-/
def IsSimpleProduct (p : ℕ) (G : Type) [Group G] : Prop :=
  ∃ m : ℕ, 0 < m ∧ ∃ (S : Fin m → Type) (_ : ∀ i, Group (S i)),
    (∀ i, IsSimpleGroup (S i) ∧ ¬ IsMulCommutative (S i) ∧ p ∣ Nat.card (S i)) ∧
      Nonempty (G ≃* (∀ i, S i))

/--
$G$ has a normal series, with every term normal in $G$, each of whose factors is either
$p$-soluble or a direct product of nonabelian simple groups of order divisible by $p$, and which
has exactly $k$ non-$p$-soluble factors.
-/
def HasSeries (p : ℕ) (G : Type) [Group G] (k : ℕ) : Prop :=
  ∃ n : ℕ, ∃ S : Fin (n + 1) → Subgroup G,
    S 0 = ⊥ ∧ S (Fin.last n) = ⊤ ∧ (∀ i, (S i).Normal) ∧
      (∀ i : Fin n, FactorSatisfies
        (fun Q _ => IsPSoluble p Q ∨ IsSimpleProduct p Q) (S i.castSucc) (S i.succ)) ∧
      Nat.card {i : Fin n //
        FactorSatisfies (fun Q _ => ¬ IsPSoluble p Q) (S i.castSucc) (S i.succ)} = k

/--
The non-$p$-soluble length of $G$: the minimum number of non-$p$-soluble factors in an admissible
normal series, as defined by Khukhro and Shumyatsky.
-/
noncomputable def nonPSolubleLength (p : ℕ) (G : Type) [Group G] : ℕ :=
  sInf {k : ℕ | HasSeries p G k}

/--
A class of groups is a *variety* if it consists of all groups satisfying some fixed set of
identities, written as words in countably many variables.
-/
def IsVariety (V : GroupClass) : Prop :=
  ∃ W : Set (FreeGroup ℕ), ∀ (G : Type) [Group G],
    V G ↔ ∀ w ∈ W, ∀ f : FreeGroup ℕ →* G, f w = 1

/--
For a given prime $p$ and a given proper group variety $\mathcal{V}$, is there a bound for the
non-$p$-soluble length of finite groups whose Sylow $p$-subgroups belong to $\mathcal{V}$?

The existence of such a bound is known for $p = 2$
(F. Fumagalli, F. Leinen, O. Puglisi, 2022).
-/
@[category research open, question, AMS 20]
theorem kourovka_18_110 :
    ∀ p : ℕ, p.Prime → ∀ V : GroupClass, IsVariety V →
      (∃ (K : Type) (_ : Group K), ¬ V K) →
      ∃ c : ℕ, ∀ (G : Type) (_ : Group G), Finite G →
        (∀ P : Sylow p G, V (P : Subgroup G)) →
          nonPSolubleLength p G ≤ c := by
  sorry

end Kourovka.«18.110»
