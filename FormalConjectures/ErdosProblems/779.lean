/-
Copyright 2025 The Formal Conjectures Authors.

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
# Erdős Problem 779

*Reference:* [erdosproblems.com/779](https://www.erdosproblems.com/779)
-/

@[expose] public section

open Nat

namespace Erdos779

/-- For the first $n$ primes with product $P$, a prime $p$ strictly between $p_n$ and $P$
such that $P+p$ is also prime. The prime sequence in Lean starts at index zero. -/
def IsWitness (n p : ℕ) : Prop :=
  p.Prime ∧ (kthPrimorial n + p).Prime ∧ nth Nat.Prime (n - 1) < p ∧ p < kthPrimorial n

/--
Let $n>1$ and let $P$ be the product of the first $n$ primes $p_1<\cdots<p_n$.
Deaconescu asked whether there is always a prime $p_n<p<P$ such that $P+p$ is prime.
See [Deaconescu, p. 120](https://doi.org/10.2307/2975810).
-/
@[category research open, question, AMS 11]
theorem erdos_779 : ∀ n : ℕ, 1 < n → ∃ p, IsWitness n p := by
  sorry

/--
Erdős expected that the least such prime satisfies $p\leq n^{O(1)}$.
Since $n\geq 2$, a multiplicative constant can be absorbed into the exponent.
-/
@[category research open, AMS 11]
theorem erdos_779.variants.polynomial_bound :
    ∃ C : ℕ, ∀ n : ℕ, 1 < n → ∃ p, IsWitness n p ∧ p ≤ n ^ C := by
  sorry

/-- The polynomial bound implies Deaconescu's original conjecture. -/
@[category test, AMS 11]
theorem erdos_779_of_polynomial_bound (h : type_of% erdos_779.variants.polynomial_bound) :
    type_of% erdos_779 := by
  obtain ⟨_, h⟩ := h
  intro n hn
  obtain ⟨p, hp, _⟩ := h n hn
  exact ⟨p, hp⟩

/-- At the first admissible index, $3<5<6$ and $6+5=11$ is prime. -/
@[category test, AMS 11]
theorem isWitness_two_five : IsWitness 2 5 := by
  norm_num [IsWitness]

-- TODO: Formalize Deaconescu's verification for 2 ≤ n ≤ 1000.

end Erdos779
