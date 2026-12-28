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
# $pmp$-factorizations of finite groups

*References:*
- [arXiv:2612.34398](https://arxiv.org/abs/2612.34398)
  **On $pmp$-factorizations of finite groups**
  by *Mikhail Kabenyuk*, the Conjecture in the introduction.

A product $G = A_1 \cdots A_k$ of nonempty subsets of a finite group $G$ is an *exact
factorization* if every element of $G$ has a unique representation $a_1 \cdots a_k$ with
$a_i \in A_i$. It has *type* $(a_1, \dots, a_k)$ when $|A_i| = a_i$ for each $i$. For a prime $p$,
a factorization of type $(p, m, p)$ is called a $pmp$-factorization.

It is known that $A_4$ has no $(2, 3, 2)$-factorization. Kabenyuk constructs Frobenius groups of
orders $351$ and $3875$ with no factorization of type $(3, 39, 3)$ and $(5, 155, 5)$ respectively,
and proves that every group of order $n < 351$ divisible by $9$ has a factorization of type
$(3, n/9, 3)$. The examples for $p = 2, 3, 5$ suggest the conjecture below.
-/

@[expose] public section

namespace Arxiv.«2612.34398»

/-- The subsets $A$, $B$, $C$ of a group $G$ form an **exact factorization** $G = ABC$ if every
element of $G$ can be written uniquely as $a b c$ with $a \in A$, $b \in B$ and $c \in C$. -/
def IsExactFactorization {G : Type*} [Group G] (A B C : Set G) : Prop :=
  ∀ g : G, ∃! t : A × B × C, (t.1 : G) * (t.2.1 : G) * (t.2.2 : G) = g

/-- $G$ admits a **factorization of type** $(a, b, c)$ if it has an exact factorization
$G = ABC$ with $|A| = a$, $|B| = b$ and $|C| = c$. -/
def HasFactorizationOfType {G : Type*} [Group G] (a b c : ℕ) : Prop :=
  ∃ A B C : Set G, A.ncard = a ∧ B.ncard = b ∧ C.ncard = c ∧ IsExactFactorization A B C

/--
**Conjecture (Kabenyuk, 2026).** For every prime $p$, there exist an integer $m > 1$ and a finite
group $G$ of order $p^2 m$ that admits no factorization of type $(p, m, p)$.
-/
@[category research open, AMS 20]
theorem exists_group_without_pmp_factorization :
    ∀ p : ℕ, p.Prime →
      ∃ m : ℕ, 1 < m ∧ ∃ (G : Type) (_ : Group G) (_ : Fintype G),
        Nat.card G = p ^ 2 * m ∧ ¬ HasFactorizationOfType (G := G) p m p := by
  sorry

end Arxiv.«2612.34398»
