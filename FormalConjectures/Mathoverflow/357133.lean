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
# Mathoverflow 357133: Feit–Thompson conjecture for square-free integers

The Feit–Thompson conjecture states that there are no distinct primes $p$ and $q$ such that
$\frac{p^q-1}{p-1}$ divides $\frac{q^p-1}{q-1}$. This file states the generalization to coprime
square-free integers greater than $1$. The prime case is recorded in
`FormalConjectures/Wikipedia/FeitThompsonPrimeConjecture.lean`.

*References:*
- [mathoverflow/357133](https://mathoverflow.net/questions/357133).
- Asked by [*user142929*](https://mathoverflow.net/users/142929/user142929).
-/

@[expose] public section

namespace Mathoverflow357133

/-- There are no distinct coprime square-free integers $p, q > 1$ such that
$\frac{p^q-1}{p-1}$ divides $\frac{q^p-1}{q-1}$. -/
@[category research open, AMS 11]
theorem mathoverflow_357133 :
    ∀ p q : ℕ, 1 < p → 1 < q → p ≠ q → Squarefree p → Squarefree q → Nat.Coprime p q →
      ¬ ((p ^ q - 1) / (p - 1) ∣ (q ^ p - 1) / (q - 1)) := by
  sorry

end Mathoverflow357133
