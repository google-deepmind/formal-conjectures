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
# Mathoverflow 508497: Multiplicative orders of primes modulo differences of their powers

For primes $p>q$ and a positive integer $n$, consider the multiplicative orders of $p$ and $q$
modulo $p^n-q^n$. Two conjectures assert a dichotomy: the equality of these orders either holds
for every positive $n$ or fails for infinitely many $n$; likewise, $n$ either divides the order
of $p$ for every positive $n$ or fails to divide it for infinitely many $n$.

*References:*
- [mathoverflow/508497](https://mathoverflow.net/questions/508497).
- Asked by [*John C*](https://mathoverflow.net/users/577809/john-c).
-/

@[expose] public section

namespace Mathoverflow508497

/-- The multiplicative order of the natural number $a$ modulo the natural number $b$. -/
noncomputable def multOrder (a b : ℕ) : ℕ :=
  orderOf (a : ZMod b)

/-- **Conjecture A.** For any primes $p>q$, either there are infinitely many positive integers
$n$ such that $\operatorname{ord}_{p^n-q^n}(p)\ne\operatorname{ord}_{p^n-q^n}(q)$, or these
orders are equal for every positive integer $n$. -/
@[category research open, AMS 11]
theorem mathoverflow_508497 :
    ∀ p q : ℕ, p.Prime → q.Prime → q < p →
      {n : ℕ | 1 ≤ n ∧
        multOrder p (p ^ n - q ^ n) ≠ multOrder q (p ^ n - q ^ n)}.Infinite ∨
      ∀ n : ℕ, 1 ≤ n →
        multOrder p (p ^ n - q ^ n) = multOrder q (p ^ n - q ^ n) := by
  sorry

/-- **Conjecture B.** For any primes $p>q$, either there are infinitely many positive integers
$n$ such that $n$ does not divide $\operatorname{ord}_{p^n-q^n}(p)$, or $n$ divides this order
for every positive integer $n$. -/
@[category research open, AMS 11]
theorem mathoverflow_508497.variants.divisibility :
    ∀ p q : ℕ, p.Prime → q.Prime → q < p →
      {n : ℕ | 1 ≤ n ∧ ¬ n ∣ multOrder p (p ^ n - q ^ n)}.Infinite ∨
      ∀ n : ℕ, 1 ≤ n → n ∣ multOrder p (p ^ n - q ^ n) := by
  sorry

end Mathoverflow508497
