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
# Problem 15.71

by P. P. Pálfy

The problem is attributed to B. Huppert.

*References:*
- [The Kourovka Notebook](https://arxiv.org/abs/1401.0300v52), Problem 15.71.
-/

@[expose] public section

namespace Kourovka.«15.71»

/-- The set $\rho(G)$ of prime divisors of the degrees of irreducible complex characters of
$G$. -/
def characterDegreePrimes (G : Type*) [Group G] : Set ℕ :=
  {p | p.Prime ∧ ∃ V : FDRep ℂ G, CategoryTheory.Simple V ∧ p ∣ Module.finrank ℂ V}

/--
(B. Huppert). Let $G$ be a finite solvable group, and let $\rho(G)$ denote the set of prime
divisors of the degrees of irreducible characters of $G$. Is it true that there always exists an
irreducible character of $G$ whose degree is divisible by at least $|\rho(G)|/2$ different
primes?
-/
@[category research open, question, AMS 20]
theorem kourovka_15_71 :
    ∀ (G : Type) [Group G] [Finite G], Group.IsSolvable G →
      ∃ V : FDRep ℂ G, CategoryTheory.Simple V ∧
        ((characterDegreePrimes G).ncard : ℝ) / 2 ≤
          ((Module.finrank ℂ V).primeFactors.card : ℝ) := by
  sorry

/-- Every prime dividing the degree of an irreducible character belongs to $\rho(G)$. -/
@[category test, AMS 20]
theorem primeFactors_subset_characterDegreePrimes {G : Type*} [Group G] (V : FDRep ℂ G)
    (hV : CategoryTheory.Simple V) :
    ((Module.finrank ℂ V).primeFactors : Set ℕ) ⊆ characterDegreePrimes G := by
  intro p hp
  have hp' := Nat.mem_primeFactors.mp hp
  exact ⟨hp'.1, V, hV, hp'.2.1⟩

end Kourovka.«15.71»
