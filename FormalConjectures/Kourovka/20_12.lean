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
# Conjecture 20.12

by G. M. Bergman

*Reference:* [The Kourovka Notebook](https://arxiv.org/abs/1401.0300v52), Problem 20.12.
-/

@[expose] public section

namespace Kourovka.«20.12»

/--
A group $G$ has the unique $n$-fold product property (u.-$n$-p.) if for every $n$-tuple of
finite nonempty subsets $A_{1},\dots,A_{n}\subseteq G$ there exists $g\in G$ which can be
written in one and only one way as $g=a_{1}\cdots a_{n}$ with $a_{i}\in A_{i}$.
-/
def HasUniqueNProd (n : ℕ) (G : Type*) [Group G] : Prop :=
  ∀ A : Fin n → Finset G, (∀ i, (A i).Nonempty) →
    ∃ g : G, ∃! a : Fin n → G, (∀ i, a i ∈ A i) ∧ (List.ofFn a).prod = g

/--
Let us say that a group $G$ has the unique $n$-fold product property (u.-$n$-p.) if for every
$n$-tuple of finite nonempty subsets $A_{1},\dots,A_{n}\subseteq G$ there exists $g\in G$ which
can be written in one and only one way as $g=a_{1}\cdots a_{n}$ with $a_{i}\in A_{i}$. It is
easy to see that u.-$n$-p. implies u.-$m$-p. for $n\geqslant m$ (since some of the $A_{i}$ can
be $\{1\}$). Are the conditions u.-$n$-p. ($n\geqslant 2$) all equivalent to u.-2-p., the usual
unique product condition?
-/
@[category research open, question, AMS 20]
theorem kourovka_20_12 :
    ∀ (G : Type) (_ : Group G) (n : ℕ), 2 ≤ n → (HasUniqueNProd n G ↔ HasUniqueNProd 2 G) := by
  sorry

end Kourovka.«20.12»
