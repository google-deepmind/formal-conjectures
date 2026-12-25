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
# Problem 21.95

by N. V. Maslova

*Reference:* [The Kourovka Notebook](https://arxiv.org/abs/1401.0300v52), Problem 21.95.

If a finite group is recognizable by the isomorphism type of its Gruenberg--Kegel graph, then
it is almost simple (P. J. Cameron, N. V. Maslova, J. Algebra, 607 (2022), 186--213).
-/

@[expose] public section

namespace Kourovka.«21.95»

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

/--
A finite group is almost simple if it has a nonabelian simple normal subgroup whose
centralizer is trivial. Equivalently, $\operatorname{Inn}(S) \leqslant G \leqslant
\operatorname{Aut}(S)$ for a nonabelian finite simple group $S$.
-/
def IsAlmostSimple (G : Type*) [Group G] : Prop :=
  ∃ N : Subgroup G, N.Normal ∧ IsSimpleGroup N ∧ ¬ IsMulCommutative N ∧
    Subgroup.centralizer (N : Set G) = ⊥

/--
Is there an almost simple but not simple finite group which is recognizable by the isomorphism
type of its Gruenberg--Kegel graph?
-/
@[category research open, question, AMS 20]
theorem kourovka_21_95 :
    ∃ G : FinGrp, IsAlmostSimple G.carrier ∧ ¬ IsSimpleGroup G.carrier ∧
      RecognizableByPrimeGraph G := by
  sorry

/-- The prime graph of the trivial group has no vertices. -/
@[category test, AMS 20]
theorem primeGraph_punit_no_vertex :
    IsEmpty {p : ℕ // p.Prime ∧ p ∣ Nat.card PUnit} := by
  constructor
  rintro ⟨p, hp, hdvd⟩
  have hcard : Nat.card PUnit = 1 := Nat.card_unique
  rw [hcard] at hdvd
  exact hp.ne_one (Nat.dvd_one.mp hdvd)

/-- A cyclic group of prime order is simple. -/
@[category test, AMS 20]
theorem isSimpleGroup_zmod_prime (p : ℕ) [Fact p.Prime] :
    IsSimpleGroup (Multiplicative (ZMod p)) := by
  apply isSimpleGroup_of_prime_card (p := p)
  simp [Nat.card_eq_fintype_card, ZMod.card]

/-- An abelian group is not almost simple, since it has no nonabelian simple subgroup. -/
@[category test, AMS 20]
theorem not_isAlmostSimple_of_comm {G : Type*} [CommGroup G] : ¬ IsAlmostSimple G := by
  rintro ⟨N, _, _, hN, _⟩
  exact hN (IsMulCommutative.of_comm (fun a b => Subtype.ext (mul_comm a.1 b.1)))

end Kourovka.«21.95»
