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
# Sun's prime-plus-triangular-number conjecture

This file states the assertion in Conjecture 1.1 that every natural number other than $216$
is the sum of a triangular number and either zero or a prime.

The source allows integer triangular indices. Nonnegative indices give the same values,
since $T_{-k-1} = T_k$ for $k \ge 0$.

*Reference:*
- Zhi-Wei Sun, [On sums of primes and triangular numbers](https://arxiv.org/abs/0803.3737),
  Journal of Combinatorics and Number Theory 1 (2009), 65-76, Conjecture 1.1.
-/

@[expose] public section

namespace SunPrimeTriangular

/-- Every natural number $n \ne 216$ has the form $p + k(k+1)/2$, where $k \ge 0$
and $p$ is either zero or a prime. -/
@[category research open, AMS 11]
theorem prime_add_triangular (n : ℕ) (hn : n ≠ 216) :
    ∃ p k : ℕ, (p = 0 ∨ p.Prime) ∧ n = p + Nat.triangular k := by
  sorry

end SunPrimeTriangular
