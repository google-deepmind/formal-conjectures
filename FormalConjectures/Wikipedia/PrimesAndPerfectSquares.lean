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
# Primes and perfect squares

*Reference:* [Wikipedia](https://en.wikipedia.org/wiki/Landau%27s_problems#Near-square_primes)
-/

@[expose] public section


namespace PrimesAndPerfectSquares

/--
Are there infinitely many primes $p$ such that $p - 1$ is a perfect square? In other words: Are there infinitely many primes of the form $n^2 + 1$?
-/
@[category research open, question, AMS 11]
theorem infinite_prime_sq_add_one :
    {n : ℕ | Prime (n^2 + 1)}.Infinite := by
  sorry

/--
Iwaniec (1978): infinitely many $n$ have $n^2 + 1$ with at most two prime factors, counted
with multiplicity, i.e. $\Omega(n^2 + 1) \le 2$.

[Iw78] Iwaniec, H., "Almost-primes represented by quadratic polynomials", Invent. Math. 47
(1978), 171-188.
-/
@[category research solved, AMS 11]
theorem infinite_sq_add_one_almost_prime :
    {n : ℕ | Nat.IsAtMostAlmostPrime 2 (n ^ 2 + 1)}.Infinite := by
  sorry

end PrimesAndPerfectSquares
