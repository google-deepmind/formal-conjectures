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
# Mathoverflow 509408: A two-dimensional lattice analogue of Cramér's conjecture

The following conjecture generalizes a strong form of Cramér's conjecture on prime gaps.
For coprime integers $1<x<y$, it asks for a prime $nx+my$ with positive coefficients
$n$ and $m$ bounded by $\lceil\ln^2 y\rceil$ and $\lceil\ln^2 x\rceil$, respectively.
Taking $x=2$ forces $m=1$, which gives a Cramér-type condition on primes shortly after $y$.

*References:*
- [mathoverflow/509408](https://mathoverflow.net/questions/509408).
- Asked by [*Đào Thanh Oai*](https://mathoverflow.net/users/122662/%c4%90%c3%a0o-thanh-oai).
-/

@[expose] public section

namespace Mathoverflow509408

/-- For all coprime integers $1<x<y$, there exist positive integers
$n\le\lceil\ln^2 y\rceil$ and $m\le\lceil\ln^2 x\rceil$ such that $nx+my$ is prime. -/
@[category research open, AMS 11]
theorem mathoverflow_509408 :
    ∀ x y : ℕ, 1 < x → x < y → Nat.Coprime x y →
      ∃ n m : ℕ, 1 ≤ n ∧ 1 ≤ m ∧
        (n : ℤ) ≤ ⌈Real.log (y : ℝ) ^ 2⌉ ∧
        (m : ℤ) ≤ ⌈Real.log (x : ℝ) ^ 2⌉ ∧
        (n * x + m * y).Prime := by
  sorry

/-- The restricted conjecture: the same conclusion when $x<y$ are both primes. -/
@[category research open, AMS 11]
theorem mathoverflow_509408.variants.primes :
    ∀ x y : ℕ, x.Prime → y.Prime → x < y →
      ∃ n m : ℕ, 1 ≤ n ∧ 1 ≤ m ∧
        (n : ℤ) ≤ ⌈Real.log (y : ℝ) ^ 2⌉ ∧
        (m : ℤ) ≤ ⌈Real.log (x : ℝ) ^ 2⌉ ∧
        (n * x + m * y).Prime := by
  sorry

end Mathoverflow509408
