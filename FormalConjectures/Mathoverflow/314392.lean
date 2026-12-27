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
# Mathoverflow 314392: Arithmetic progressions with prescribed numbers of prime factors

By the Green-Tao theorem there are arbitrarily long arithmetic progressions of primes. Given
positive integers $a_0, \dots, a_k$, is there an arithmetic progression $x, x + y, \dots, x + ky$
of positive integers such that $x + jy$ has exactly $a_j$ prime factors, counted with
multiplicity, for each $j$?

The asker notes that the terms should perhaps also be required to be pairwise coprime, since
otherwise the case $a_0 = \dots = a_k$ is trivial: multiplying a Green-Tao progression by a
suitable constant gives terms with the same number of prime factors. The statement below includes
the pairwise coprime condition.

*References:*
- [mathoverflow/314392](https://mathoverflow.net/questions/314392).
-/

@[expose] public section

namespace Mathoverflow314392

/-- Given positive integers $a_0, \dots, a_k$, is there an arithmetic progression
$x, x + y, \dots, x + ky$ of positive integers whose terms are pairwise coprime and such that
$x + jy$ has exactly $a_j$ prime factors counted with multiplicity? -/
@[category research open, question, AMS 11]
theorem mathoverflow_314392 :
    ∀ k : ℕ, ∀ a : Fin (k + 1) → ℕ, (∀ j, 0 < a j) →
      ∃ x y : ℕ, 0 < x ∧ 0 < y ∧
        (∀ i j : Fin (k + 1), i ≠ j → Nat.Coprime (x + i * y) (x + j * y)) ∧
        ∀ j : Fin (k + 1), ArithmeticFunction.cardFactors (x + j * y) = a j := by
  sorry

end Mathoverflow314392
