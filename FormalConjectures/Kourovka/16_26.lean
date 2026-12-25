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
# Problem 16.26

by A. V. Vasil'ev

*Reference:* [The Kourovka Notebook](https://arxiv.org/abs/1401.0300v52), Problem 16.26.
-/

@[expose] public section

namespace Kourovka.«16.26»

/--
The prime graphs of finite groups $G$ and $H$ coincide if the sets of primes dividing their
orders are the same, $\pi(G) = \pi(H)$, and for any distinct $p, q \in \pi(G)$ there is an
element of order $pq$ in $G$ if and only if there is such an element in $H$.
-/
def SamePrimeGraph (G H : Type) [Group G] [Group H] : Prop :=
  {p : ℕ | p.Prime ∧ p ∣ Nat.card G} = {p : ℕ | p.Prime ∧ p ∣ Nat.card H} ∧
    ∀ p q : ℕ, p.Prime → q.Prime → p ≠ q → p ∣ Nat.card G → q ∣ Nat.card G →
      ((∃ g : G, orderOf g = p * q) ↔ ∃ h : H, orderOf h = p * q)

/-- Every group has the same prime graph as itself. -/
@[category test, AMS 20]
theorem samePrimeGraph_refl (G : Type) [Group G] : SamePrimeGraph G G :=
  ⟨rfl, fun _ _ _ _ _ _ _ => Iff.rfl⟩

/-- Having the same prime graph is a symmetric relation. -/
@[category test, AMS 20]
theorem samePrimeGraph_symm {G H : Type} [Group G] [Group H] (h : SamePrimeGraph G H) :
    SamePrimeGraph H G := by
  obtain ⟨hπ, hord⟩ := h
  refine ⟨hπ.symm, fun p q hp hq hpq hpH hqH => ?_⟩
  have hpG : p ∣ Nat.card G := by
    have : p ∈ {p : ℕ | p.Prime ∧ p ∣ Nat.card H} := ⟨hp, hpH⟩
    rw [← hπ] at this
    exact this.2
  have hqG : q ∣ Nat.card G := by
    have : q ∈ {p : ℕ | p.Prime ∧ p ∣ Nat.card H} := ⟨hq, hqH⟩
    rw [← hπ] at this
    exact this.2
  exact (hord p q hp hq hpq hpG hqG).symm

/-- A cyclic group of prime order $p$ has $\pi(G) = \{p\}$. -/
@[category test, AMS 20]
theorem primeDivisors_cyclic_prime (p : ℕ) (hp : p.Prime) :
    {q : ℕ | q.Prime ∧ q ∣ Nat.card (Multiplicative (ZMod p))} = {p} := by
  have : Fact p.Prime := ⟨hp⟩
  ext q
  simp only [Set.mem_ofPred_eq, Set.mem_singleton_iff]
  rw [Nat.card_eq_fintype_card, Fintype.card_multiplicative, ZMod.card]
  exact ⟨fun ⟨hq, hdvd⟩ => (Nat.prime_dvd_prime_iff_eq hq hp).mp hdvd,
    fun h => h.symm ▸ ⟨hp, dvd_rfl⟩⟩

/--
We say that the prime graphs of finite groups $G$ and $H$ coincide if the sets of primes
dividing their orders are the same, $\pi(G) = \pi(H)$, and for any distinct $p, q \in \pi(G)$
there is an element of order $pq$ in $G$ if and only if there is such an element in $H$.

Does there exist a positive integer $k$ such that there are no $k$ pairwise non-isomorphic
finite non-abelian simple groups with the same graphs of primes?

Conjecture: $k = 5$.
-/
@[category research open, question, AMS 20]
theorem kourovka_16_26 :
    ∃ k : ℕ, 0 < k ∧ ∀ S : Fin k → FiniteGrp.{0},
      (∀ i, IsSimpleGroup (S i)) → (∀ i, ∃ a b : S i, a * b ≠ b * a) →
      (∀ i j, i ≠ j → ¬ Nonempty (S i ≃* S j)) →
      ¬ ∀ i j, SamePrimeGraph (S i) (S j) := by
  sorry

/-- Conjecture: $k = 5$ in Problem 16.26. -/
@[category research open, AMS 20]
theorem kourovka_16_26.variants.five :
    ∀ S : Fin 5 → FiniteGrp.{0},
      (∀ i, IsSimpleGroup (S i)) → (∀ i, ∃ a b : S i, a * b ≠ b * a) →
      (∀ i j, i ≠ j → ¬ Nonempty (S i ≃* S j)) →
      ¬ ∀ i j, SamePrimeGraph (S i) (S j) := by
  sorry

end Kourovka.«16.26»
