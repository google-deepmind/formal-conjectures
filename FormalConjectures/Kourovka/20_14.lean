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
# Conjecture 20.14

by G. M. Bergman

*Reference:* [The Kourovka Notebook](https://arxiv.org/abs/1401.0300v52), Problem 20.14.
-/

@[expose] public section

namespace Kourovka.«20.14»

/-- A class $\mathcal{V}$ of groups, given as a predicate on groups, is a *variety* if it is
invariant under isomorphism and closed under subgroups, homomorphic images and arbitrary direct
products. -/
def IsVariety (V : ∀ (G : Type) [Group G], Prop) : Prop :=
  (∀ (G H : Type) [Group G] [Group H], Nonempty (G ≃* H) → V G → V H) ∧
  (∀ (G : Type) [Group G], V G → ∀ H : Subgroup G, V H) ∧
  (∀ (G : Type) [Group G], V G → ∀ (N : Subgroup G) [N.Normal], V (G ⧸ N)) ∧
  (∀ (ι : Type) (G : ι → Type) [∀ i, Group (G i)], (∀ i, V (G i)) → V (∀ i, G i))

/-- The verbal subgroup of $F$ associated with a variety $\mathcal{V}$: the intersection of all
normal subgroups $N$ of $F$ such that $F / N \in \mathcal{V}$. For $F$ a free product of groups
in $\mathcal{V}$, the quotient by this subgroup is the coproduct in $\mathcal{V}$. -/
def verbalSubgroup (V : ∀ (G : Type) [Group G], Prop) (F : Type) [Group F] : Subgroup F :=
  sInf { N : Subgroup F | N.Normal ∧ ∀ (_ : N.Normal), V (F ⧸ N) }

/-- The verbal subgroup associated with a variety is normal. -/
instance verbalSubgroup_normal (V : ∀ (G : Type) [Group G], Prop) (F : Type) [Group F] :
    (verbalSubgroup V F).Normal :=
  ⟨fun {n} hn g => by
    rw [verbalSubgroup, Subgroup.mem_sInf] at hn ⊢
    intro N hN
    have : N.Normal := hN.1
    exact (this.conj_mem n (hn N hN) g)⟩

/-- The coproduct in the variety $\mathcal{V}$ of two groups. -/
abbrev VarCoprod (V : ∀ (G : Type) [Group G], Prop) (A B : Type) [Group A] [Group B] : Type _ :=
  Monoid.Coprod A B ⧸ verbalSubgroup V (Monoid.Coprod A B)

/--
Do there exist a variety $\mathcal{V}$ of groups and a group $G \in \mathcal{V}$ such that the
coproduct in $\mathcal{V}$ of two copies of $G$ is embeddable in $G$, but the coproduct of three
such copies is not?

This is Problem 20.14(a). The coproduct of three copies is realized as the coproduct in
$\mathcal{V}$ of $G$ with the coproduct in $\mathcal{V}$ of two copies of $G$.
-/
@[category research open, question, AMS 20]
theorem kourovka_20_14a :
    ∃ (V : ∀ (G : Type) [Group G], Prop), IsVariety V ∧
      ∃ (G : Type) (_ : Group G), V G ∧
        (∃ f : VarCoprod V G G →* G, Function.Injective f) ∧
        ¬ ∃ f : VarCoprod V G (VarCoprod V G G) →* G, Function.Injective f := by
  sorry

end Kourovka.«20.14»
