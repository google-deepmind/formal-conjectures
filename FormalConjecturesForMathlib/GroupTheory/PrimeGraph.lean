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

public import Mathlib.Combinatorics.SimpleGraph.Maps
public import Mathlib.Data.Set.Card
public import Mathlib.GroupTheory.OrderOfElement

/-!
# The Gruenberg--Kegel graph (prime graph) of a finite group

The Gruenberg--Kegel graph of a finite group $G$ has as vertices the prime divisors of $|G|$, and
distinct vertices $p$ and $q$ are adjacent if and only if $G$ has an element of order $pq$. A finite
group is recognizable by its prime graph if every finite group with an isomorphic prime graph is
isomorphic to it.

*Reference:* [The Kourovka Notebook](https://arxiv.org/abs/1401.0300v52), Problems 19.52, 21.94
and 21.95.
-/

@[expose] public section

namespace Group

/-- A bundled finite group, used to quantify over isomorphism types of finite groups. -/
structure FinGrp where
  /-- The underlying type. -/
  carrier : Type
  /-- The group structure. -/
  [group : Group carrier]
  /-- Finiteness of the underlying type. -/
  [finite : Finite carrier]

attribute [instance] FinGrp.group FinGrp.finite

/--
The Gruenberg--Kegel graph (prime graph) of a finite group $G$: vertices are the prime divisors
of $|G|$, and distinct vertices $p$ and $q$ are adjacent if and only if $G$ has an element of
order $pq$. The graph is regarded as unlabelled.
-/
def primeGraph (G : Type*) [Group G] [Finite G] :
    SimpleGraph {p : ℕ // p.Prime ∧ p ∣ Nat.card G} :=
  SimpleGraph.fromRel fun p q => ∃ g : G, orderOf g = p.1 * q.1

/--
A finite group $G$ is recognizable by the isomorphism type of its Gruenberg--Kegel graph if
every finite group whose unlabelled prime graph is isomorphic to that of $G$ is isomorphic
to $G$.
-/
def RecognizableByPrimeGraph (G : FinGrp) : Prop :=
  ∀ H : FinGrp, Nonempty (primeGraph G.carrier ≃g primeGraph H.carrier) →
    Nonempty (G.carrier ≃* H.carrier)

end Group
