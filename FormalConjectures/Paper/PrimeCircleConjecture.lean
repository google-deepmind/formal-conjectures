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
# The prime circle conjecture

A *prime circle* of order $2n$ is a circular arrangement of the numbers $1, \dots, 2n$ in which
every two adjacent numbers, including the last and the first, have a prime sum. For $n \ge 2$,
this is equivalent to the *prime sum graph* $\Gamma_n$ with vertex set $\{1, \dots, 2n\}$, in
which two distinct vertices are adjacent when their sum is prime, having a Hamiltonian cycle.
For $n = 1$, the circular arrangement $(1, 2)$ is a prime circle, but $\Gamma_1$ is a single edge
and has no cycle.

Filz posed the conjecture in 1982, and it is recorded in Guy's *Unsolved Problems in Number
Theory*. In 2026 She proved that a prime circle of order $2n$ exists for every sufficiently large
$n$, but the conjecture for every $n \ge 1$ remains open.

*References:*
* [West] D. B. West, *Open problems: traversal by prime sum.*
  [dwest.web.illinois.edu](https://dwest.web.illinois.edu/openp/primegraph.html)
* [MathWorld] E. W. Weisstein, *Prime Circle*, MathWorld.
  [mathworld.wolfram.com](https://mathworld.wolfram.com/PrimeCircle.html)
* [Sh26] Y.-F. She (2026). "Hamiltonicity in graphs defined by primes and primitive elements."
  [arXiv:2609.19114](https://arxiv.org/abs/2609.19114)
-/

@[expose] public section

open SimpleGraph

namespace PrimeCircleConjecture

/--
The **prime sum graph** $\Gamma_n$: the graph with vertex set $\{1, \dots, 2n\}$ (represented by
$0, \dots, 2n - 1$, with vertex $i$ standing for the number $i + 1$) in which two distinct
vertices are adjacent exactly when their sum is prime.
-/
def primeSumGraph (n : ℕ) : SimpleGraph (Fin (2 * n)) where
  Adj i j := i ≠ j ∧ ((i : ℕ) + 1 + ((j : ℕ) + 1)).Prime
  symm := ⟨fun i j h => ⟨h.1.symm, by rw [Nat.add_comm]; exact h.2⟩⟩
  loopless := ⟨fun _ h => h.1 rfl⟩

instance (n : ℕ) : DecidableRel (primeSumGraph n).Adj := fun i j =>
  inferInstanceAs (Decidable (i ≠ j ∧ ((i : ℕ) + 1 + ((j : ℕ) + 1)).Prime))

/--
**The prime circle conjecture (Filz, 1982).**

For every $n \ge 2$, the prime sum graph $\Gamma_n$ on $\{1, \dots, 2n\}$ is Hamiltonian; that
is, $1, \dots, 2n$ can be arranged in a circle so that every two adjacent numbers
have a prime sum.
-/
@[category research open, AMS 5 11]
theorem prime_circle_conjecture : ∀ n : ℕ, 2 ≤ n → (primeSumGraph n).IsHamiltonian := by
  sorry

/--
**She (2026): the prime circle conjecture holds for all sufficiently large $n$.**

*Reference:* [Sh26] ([arXiv:2609.19114](https://arxiv.org/abs/2609.19114)).
-/
@[category research solved, AMS 5 11]
theorem prime_circle_conjecture.variants.sufficiently_large :
    ∃ n₀ : ℕ, ∀ n : ℕ, n₀ ≤ n → (primeSumGraph n).IsHamiltonian := by
  sorry

/-- The prime sum graph $\Gamma_1$ on $\{1, 2\}$ consists of the single edge $1 - 2$. -/
@[category test, AMS 5 11]
theorem primeSumGraph_one_adj : (primeSumGraph 1).Adj ⟨0, by norm_num⟩ ⟨1, by norm_num⟩ := by
  refine ⟨by decide, ?_⟩
  norm_num [Nat.Prime]

/-- $\Gamma_1$ has two vertices joined by an edge, so it has no cycle and is not Hamiltonian. -/
@[category test, AMS 5 11]
theorem primeSumGraph_one_not_isHamiltonian : ¬ (primeSumGraph 1).IsHamiltonian := by
  intro hH
  obtain ⟨a, p, hp⟩ := hH (by simp)
  have h3 := hp.isCycle.three_le_length
  have hcard := hp.isCycle.support_nodup.length_le_card
  have hlen := p.length_support
  simp only [List.length_tail, Fintype.card_fin] at hcard
  omega

/-- Vertices $2$ and $4$ of $\Gamma_2$ are not adjacent, since $2 + 4 = 6$ is not prime. -/
@[category test, AMS 5 11]
theorem primeSumGraph_two_not_adj : ¬ (primeSumGraph 2).Adj ⟨1, by norm_num⟩ ⟨3, by norm_num⟩ := by
  rintro ⟨-, h⟩
  norm_num at h

/-- In $\Gamma_n$, every edge joins an odd number to an even number, since the sum of two odd
numbers or of two even numbers is even and greater than $2$. -/
@[category test, AMS 5 11]
theorem primeSumGraph_adj_odd_even {n : ℕ} {i j : Fin (2 * n)} (h : (primeSumGraph n).Adj i j) :
    (i : ℕ) % 2 ≠ (j : ℕ) % 2 := by
  obtain ⟨hne, hp⟩ := h
  intro hpar
  have hne' : (i : ℕ) ≠ (j : ℕ) := fun h => hne (Fin.ext h)
  have heven : Even ((i : ℕ) + 1 + ((j : ℕ) + 1)) := by
    rw [Nat.even_iff]
    omega
  have h2 := hp.even_iff.mp heven
  omega

end PrimeCircleConjecture
