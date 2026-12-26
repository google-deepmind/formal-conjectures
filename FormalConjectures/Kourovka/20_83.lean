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
# Conjecture 20.83

by D. O. Revin and A. V. Zavarnitsine

*Reference:* [The Kourovka Notebook](https://arxiv.org/abs/1401.0300v52), Problem 20.83.
-/

@[expose] public section

namespace Kourovka.«20.83»

/-- A class $\mathfrak{X}$ of finite groups, given as a predicate on groups, is *closed under
taking subgroups, homomorphic images, and extensions* if it is invariant under isomorphism and
closed under taking subgroups, quotients, and extensions. -/
def IsClosedClass (X : ∀ (G : Type) [Group G], Prop) : Prop :=
  (∀ (G H : Type) [Group G] [Group H], Nonempty (G ≃* H) → X G → X H) ∧
  (∀ (G : Type) [Group G], Finite G → X G → ∀ H : Subgroup G, X H) ∧
  (∀ (G : Type) [Group G], Finite G → X G → ∀ (N : Subgroup G) [N.Normal], X (G ⧸ N)) ∧
  (∀ (G : Type) [Group G], Finite G → ∀ (N : Subgroup G) [N.Normal],
    X N → X (G ⧸ N) → X G)

/-- A subgroup $H$ of a finite group $G$ is *$\mathfrak{X}$-maximal* if $H \in \mathfrak{X}$ and
$H$ is maximal with respect to inclusion among the subgroups of $G$ belonging to
$\mathfrak{X}$. -/
def IsXMaximal (X : ∀ (G : Type) [Group G], Prop) {G : Type} [Group G] (H : Subgroup G) :
    Prop :=
  X H ∧ ∀ K : Subgroup G, H ≤ K → X K → K = H

/-- A subgroup $H$ of a finite group $G$ is *$\mathfrak{X}$-submaximal* if there exists an
embedding of $G$ into a finite group $G^*$ such that $G$ is subnormal in $G^*$ and $H$ coincides
with the intersection of $G$ and an $\mathfrak{X}$-maximal subgroup of $G^*$. -/
def IsXSubmaximal (X : ∀ (G : Type) [Group G], Prop) {G : Type} [Group G] (H : Subgroup G) :
    Prop :=
  ∃ (G' : Type) (_ : Group G') (_ : Finite G') (e : G →* G'), Function.Injective e ∧
    (e.range).IsSubnormal ∧
    ∃ M : Subgroup G', IsXMaximal X M ∧ H = (M.comap e)

/--
Let $\mathfrak{X}$ be a class of finite groups that is closed with respect to taking subgroups,
homomorphic images, and extensions. A subgroup $H$ of a finite group $G$ is said to be
$\mathfrak{X}$-submaximal if there exists an embedding of $G$ into a group $G^*$ such that $G$ is
subnormal in $G^*$ and $H$ coincides with the intersection of $G$ and an $\mathfrak{X}$-maximal
subgroup of $G^*$.

Suppose that all $\mathfrak{X}$-submaximal subgroups of a characteristic subgroup $N$ of a finite
group $G$ are conjugate in $N$. Does it follow that $HN/N$ is an $\mathfrak{X}$-submaximal
subgroup of $G/N$ for every $\mathfrak{X}$-submaximal subgroup $H$ of $G$?
-/
@[category research open, question, AMS 20]
theorem kourovka_20_83 :
    ∀ (X : ∀ (G : Type) [Group G], Prop), IsClosedClass X →
      ∀ (G : Type) [Group G] [Finite G] (N : Subgroup G) [N.Characteristic],
        (∀ H K : Subgroup N, IsXSubmaximal X H → IsXSubmaximal X K →
          ∃ n : N, H.map (MulAut.conj n).toMonoidHom = K) →
        ∀ H : Subgroup G, IsXSubmaximal X H →
          IsXSubmaximal X ((H.map (QuotientGroup.mk' N)) : Subgroup (G ⧸ N)) := by
  sorry

end Kourovka.«20.83»
