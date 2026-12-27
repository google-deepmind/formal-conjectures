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
# Mathoverflow 518284: The factorizable number of finite groups

Let $G$ be a finite group of order $n$ and let $\Omega(n)$ be the number of prime factors of $n$,
counted with multiplicity. For an ordered factorization $n = a_1 \cdots a_k$ into integers
$a_i > 1$, the group $G$ has an $(a_1, \dots, a_k)$-factorization if there are subsets
$A_1, \dots, A_k \subseteq G$ with $|A_i| = a_i$ and $G = A_1 \cdots A_k$. For $k \geq 2$, $G$ is
$k$-factorizable if it has an $(a_1, \dots, a_k)$-factorization for every such ordered
factorization of $n$, and every finite group is $1$-factorizable. The factorizable number of a
nontrivial finite group is
$$k_0(G) = \max\{k \in \{1, \dots, \Omega(n)\} : G \text{ is } k\text{-factorizable}\}.$$

Does there exist a finite group $G$ with $2 < k_0(G) < \Omega(|G|)$? In every example known to the
asker, $k_0(G)$ is $\Omega(n)$ or at most $2$, and the dichotomy is complete for groups of order at
most $100$.

*References:*
- [mathoverflow/518284](https://mathoverflow.net/questions/518284).
- M. Kabenyuk, *Factorizations of finite groups*,
  [arXiv:2102.08605](https://arxiv.org/abs/2102.08605).
- M. H. Hooshmand, *Basic results on an unsolved problem about factorization of finite groups*,
  Comm. Algebra **49** (2021), 2927--2933.
- E. I. Khukhro and V. D. Mazurov (eds.), *The Kourovka Notebook*, 19.35 and 20.37,
  [arXiv:1401.0300](https://arxiv.org/abs/1401.0300).
-/

@[expose] public section

open scoped Pointwise

namespace Mathoverflow518284

/-- The product $A_1 \cdots A_k$ of a list of subsets of a group $G$. -/
def setListProd {G : Type*} [Group G] : List (Set G) → Set G
  | [] => 1
  | A :: As => A * setListProd As

/-- $G$ has an $(a_1, \dots, a_k)$-factorization: there are subsets $A_1, \dots, A_k \subseteq G$
with $|A_i| = a_i$ and $G = A_1 \cdots A_k$. -/
def HasFactorization (G : Type*) [Group G] (a : List ℕ) : Prop :=
  ∃ A : List (Set G), List.Forall₂ (fun S n => S.ncard = n) A a ∧ setListProd A = Set.univ

/-- $G$ is $k$-factorizable: for $k \geq 2$, it has an $(a_1, \dots, a_k)$-factorization for every
ordered factorization of $|G|$ into $k$ integers greater than $1$; every finite group is
$1$-factorizable. -/
def IsKFactorizable (G : Type*) [Group G] (k : ℕ) : Prop :=
  k = 1 ∨ ∀ a : List ℕ, a.length = k → (∀ x ∈ a, 1 < x) → a.prod = Nat.card G →
    HasFactorization G a

/-- The factorizable number $k_0(G) = \max\{k \in \{1, \dots, \Omega(|G|)\} :
G \text{ is } k\text{-factorizable}\}$, where $\Omega$ counts prime factors with multiplicity. -/
noncomputable def factorizableNumber (G : Type*) [Group G] : ℕ :=
  sSup {k | 1 ≤ k ∧ k ≤ ArithmeticFunction.cardFactors (Nat.card G) ∧ IsKFactorizable G k}

/-- Does some finite group $G$ satisfy $2 < k_0(G) < \Omega(|G|)$? -/
@[category research open, question, AMS 5 20]
theorem mathoverflow_518284 :
    ∃ (G : Type) (_ : Group G) (_ : Finite G),
      2 < factorizableNumber G ∧
        factorizableNumber G < ArithmeticFunction.cardFactors (Nat.card G) := by
  sorry

end Mathoverflow518284
