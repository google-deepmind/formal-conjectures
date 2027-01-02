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
# Problem 10.49

by B. Poizat

*References:*
- [The Kourovka Notebook](https://arxiv.org/abs/1401.0300v52), Problem 10.49.
-/

@[expose] public section

namespace Kourovka.«10.49»

open scoped Pointwise

/-- The conjugacy class of an element $x$. -/
def conjugacyClass {G : Type*} [Group G] (x : G) : Set G :=
  {y | IsConj x y}

/-- $H$ is a maximal abelian subgroup of $G$. -/
def IsMaximalAbelian {G : Type*} [Group G] (H : Subgroup G) : Prop :=
  Maximal (fun K : Subgroup G => IsMulCommutative K) H

/--
Does there exist a group $G$ satisfying the following four conditions?
1. $G$ is simple and there is an integer $n$ such that $G = C^n$ for every nontrivial conjugacy
   class $C$.
2. All maximal abelian subgroups of $G$ are conjugate in $G$.
3. Every maximal abelian subgroup $H$ of $G$ is self-normalizing and equals the centralizer of
   each of its nontrivial elements.
4. There is an integer $m$ such that for every maximal abelian subgroup $H$ and every
   $a \in G \setminus H$, every element of $G$ is a product of $m$ elements of the coset $aH$.

In condition 1 the identity class is necessarily excluded, since all of its powers are trivial.
-/
@[category research open, question, AMS 3 20]
theorem kourovka_10_49 :
    ∃ (G : Type) (_ : Group G),
      IsSimpleGroup G ∧
      (∃ n : ℕ, ∀ x : G, x ≠ 1 → conjugacyClass x ^ n = Set.univ) ∧
      (∀ H K : Subgroup G, IsMaximalAbelian H → IsMaximalAbelian K →
        ∃ g : G, H.map (MulAut.conj g).toMonoidHom = K) ∧
      (∀ H : Subgroup G, IsMaximalAbelian H →
        Subgroup.normalizer (H : Set G) = H ∧
          ∀ h ∈ H, h ≠ 1 → Subgroup.centralizer ({h} : Set G) = H) ∧
      (∃ m : ℕ, ∀ H : Subgroup G, IsMaximalAbelian H →
        ∀ a : G, a ∉ H → ({a} * (H : Set G)) ^ m = Set.univ) := by
  sorry

/-- The conjugacy class of the identity is trivial. -/
@[category test, AMS 20]
theorem conjugacyClass_one {G : Type*} [Group G] :
    conjugacyClass (1 : G) = {1} := by
  ext y
  simp [conjugacyClass, eq_comm]

end Kourovka.«10.49»
