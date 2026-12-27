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
# Problem 21.94

by N. V. Maslova

*Reference:* [The Kourovka Notebook](https://arxiv.org/abs/1401.0300v52), Problem 21.94.
-/

@[expose] public section

open Group

namespace Kourovka.«21.94»

/--
Are there infinitely many pairwise non-isomorphic finite groups which are recognizable by the
isomorphism type of their Gruenberg--Kegel graph?
-/
@[category research open, question, AMS 20]
theorem kourovka_21_94 :
    ∃ G : ℕ → FinGrp,
      (∀ i, RecognizableByPrimeGraph (G i)) ∧
        ∀ i j, i ≠ j → ¬ Nonempty ((G i).carrier ≃* (G j).carrier) := by
  sorry

/-- The prime graph of the trivial group has no vertices. -/
@[category test, AMS 20]
theorem primeGraph_punit_no_vertex :
    IsEmpty {p : ℕ // p.Prime ∧ p ∣ Nat.card PUnit} := by
  constructor
  rintro ⟨p, hp, hdvd⟩
  have : Nat.card PUnit = 1 := Nat.card_unique
  rw [this] at hdvd
  exact hp.ne_one (Nat.dvd_one.mp hdvd)

/-- A group of prime order has a prime graph with exactly one vertex. -/
@[category test, AMS 20]
theorem primeGraph_zmod_prime_vertex (p : ℕ) [Fact p.Prime] :
    Nonempty {q : ℕ // q.Prime ∧ q ∣ Nat.card (Multiplicative (ZMod p))} := by
  refine ⟨⟨p, Fact.out, ?_⟩⟩
  simp [Nat.card_eq_fintype_card, ZMod.card]

/-- The trivial group is recognizable by its prime graph: only the trivial group has no prime
divisors of its order. -/
@[category test, AMS 20]
theorem recognizable_punit :
    RecognizableByPrimeGraph ⟨PUnit⟩ := by
  intro H hIso
  have hcard : Nat.card H.carrier = 1 := by
    by_contra hne
    obtain ⟨q, hq, hqdvd⟩ := Nat.exists_prime_and_dvd hne
    rcases hIso with ⟨e⟩
    exact primeGraph_punit_no_vertex.false (e.symm ⟨q, hq, hqdvd⟩)
  have huniq : Subsingleton H.carrier ∧ Nonempty H.carrier :=
    Nat.card_eq_one_iff_unique.mp hcard
  have := huniq.1
  have : Unique H.carrier := uniqueOfSubsingleton huniq.2.some
  exact ⟨MulEquiv.ofUnique⟩

end Kourovka.«21.94»
