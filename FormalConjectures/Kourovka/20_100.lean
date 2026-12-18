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
# Conjecture 20.100

by Z.-W. Sun

*Reference:* [The Kourovka Notebook](https://arxiv.org/abs/1401.0300v52), Problem 20.100.

- [Su18] Z.-W. Sun, *On permutations of $\{1,\ldots,n\}$ and related topics*,
  [arXiv:1811.10503](https://arxiv.org/abs/1811.10503) (2018).
-/

@[expose] public section

namespace Kourovka.«20.100»

/--
Conjecture: Let $n$ be a positive integer, and let $G$ be a group containing no elements of
order among $2,\ldots,n+1$. Then, for any $A\subseteq G$ with $|A|=n$, we may write
$A=\{a_{1},\ldots,a_{n}\}$ with $a_{1},a_{2}^{2},\ldots,a_{n}^{n}$ pairwise distinct.

An injective map $a$ from `Fin n` into $A$ with $|A| = n$ lists the elements of $A$; the index
`i : Fin n` stands for $i + 1$. Elements of infinite order have `orderOf` equal to $0$, so they
are allowed.

The conjecture is known to hold for $n\leqslant 3$, and for torsion-free abelian groups [Su18].
-/
@[category research open, AMS 20]
theorem kourovka_20_100 :
    ∀ (G : Type) (_ : Group G) (n : ℕ), 0 < n →
      (∀ g : G, ¬ (2 ≤ orderOf g ∧ orderOf g ≤ n + 1)) →
      ∀ A : Finset G, A.card = n →
        ∃ a : Fin n → G, Function.Injective a ∧ (∀ i, a i ∈ A) ∧
          Function.Injective fun i => a i ^ (i.val + 1) := by
  sorry

end Kourovka.«20.100»
