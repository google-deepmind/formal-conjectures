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

/-! # OEIS A373350

The sequence $a(n)$ is defined as $a(1) = 1$, $a(2) = 2$. For $n > 2$, $a(n)$ is the smallest
unused positive integer such that $\omega(a(n)) \neq \omega(a(n-1))$ and
$\omega(a(n)) \neq \omega(a(n-2))$, where $\omega(m)$ denotes the number of distinct prime
factors of $m$. It is conjectured that this sequence is a permutation of the positive
integers.

*References:*
- [OEIS A373350](https://oeis.org/A373350)
-/

@[expose] public section

namespace OEISA373350

open Nat

/-- Number of distinct prime factors of m. -/
def omega (m : ℕ) : ℕ := m.primeFactors.card

/-- Definition of the sequence A373350 using a recursive predicate. -/
def IsA373350 (a : ℕ → ℕ) : Prop :=
  a 1 = 1 ∧ a 2 = 2 ∧
  ∀ n, 2 < n → a n = sInf {m |
    m > 0 ∧
    (∀ k, 1 ≤ k → k < n → a k ≠ m) ∧
    omega m ≠ omega (a (n - 1)) ∧
    omega m ≠ omega (a (n - 2))}

/-- Conjecture: The sequence defined by the A373350 recurrence is a permutation of ℕ_{≥ 1}. -/
@[category research open, AMS 11]
theorem is_permutation_a373350 :
    ∃ a : ℕ → ℕ, IsA373350 a ∧ Set.BijOn a (Set.Ici 1) (Set.Ici 1) := by
  sorry

end OEISA373350
