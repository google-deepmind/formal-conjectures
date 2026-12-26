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
# Problem 19.52

by N. V. Maslova

*Reference:* [The Kourovka Notebook](https://arxiv.org/abs/1401.0300v52), Problem 19.52.
-/

@[expose] public section

namespace Kourovka.«19.52»

/-- The vertices of the Gruenberg--Kegel graph $GK(G)$ of a finite group $G$: the prime divisors
of $|G|$. -/
def primeVertices (G : Type) [Group G] : Set ℕ :=
  {p | p.Prime ∧ p ∣ Nat.card G}

/-- Two distinct vertices $p$ and $q$ of $GK(G)$ are adjacent if and only if $pq$ is the order of
some element of $G$. -/
def PrimeGraphAdj (G : Type) [Group G] (p q : ℕ) : Prop :=
  p ≠ q ∧ ∃ g : G, orderOf g = p * q

/-- The Gruenberg--Kegel graph $GK(G)$ contains a $3$-coclique if there are three distinct prime
divisors of $|G|$, no two of which are adjacent in $GK(G)$. -/
def HasThreeCoclique (G : Type) [Group G] : Prop :=
  ∃ p ∈ primeVertices G, ∃ q ∈ primeVertices G, ∃ r ∈ primeVertices G,
    p ≠ q ∧ p ≠ r ∧ q ≠ r ∧
    ¬ PrimeGraphAdj G p q ∧ ¬ PrimeGraphAdj G p r ∧ ¬ PrimeGraphAdj G q r

/-- The Gruenberg--Kegel graphs $GK(G)$ and $GK(H)$ are isomorphic if there is a bijection
between their vertex sets that preserves adjacency in both directions. -/
def PrimeGraphIso (G H : Type) [Group G] [Group H] : Prop :=
  ∃ f : ℕ → ℕ, Set.BijOn f (primeVertices G) (primeVertices H) ∧
    ∀ p ∈ primeVertices G, ∀ q ∈ primeVertices G,
      (PrimeGraphAdj G p q ↔ PrimeGraphAdj H (f p) (f q))

/--
The Gruenberg--Kegel graph (or the prime graph) $GK(G)$ of a finite group $G$ has vertex set
consisting of all prime divisors of the order of $G$, and different vertices $p$ and $q$ are
adjacent in $GK(G)$ if and only if the number $pq$ is an element order in $G$.

Is there a finite non-solvable group $G$ such that $GK(G)$ does not contain $3$-cocliques and is
not isomorphic to the Gruenberg--Kegel graph of any finite solvable group?

It is known that there are no examples of such groups $G$ among almost simple groups.
-/
@[category research open, question, AMS 20]
theorem kourovka_19_52 :
    ∃ (G : Type) (_ : Group G) (_ : Finite G), ¬ Group.IsSolvable G ∧
      ¬ HasThreeCoclique G ∧
      ∀ (H : Type) (_ : Group H) (_ : Finite H), Group.IsSolvable H → ¬ PrimeGraphIso G H := by
  sorry

end Kourovka.«19.52»
