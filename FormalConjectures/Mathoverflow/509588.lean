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
# Mathoverflow 509588

Are there infinitely many positive integers $n$ such that the prime divisors of $n(n+1)$ are
exactly the first $k$ primes, for some $k$? By Størmer's theorem, for every fixed $k$ there are
only finitely many $n$ such that all prime divisors of $n(n+1)$ are among the first $k$ primes.

*References:*
- [mathoverflow/509588](https://mathoverflow.net/questions/509588), asked by user
  [*Euro Vidal Sampaio*](https://mathoverflow.net/users/547394/euro-vidal-sampaio).
- [A141399](https://oeis.org/A141399)
-/

@[expose] public section

namespace Mathoverflow509588

/-- Are there infinitely many positive integers $n$ for which the set of prime divisors of
$n(n+1)$ is exactly the set of the first $k$ primes, for some $k$? -/
@[category research open, question, AMS 11]
theorem mathoverflow_509588 :
    {n : ℕ | 0 < n ∧ ∃ k : ℕ,
      (n * (n + 1)).primeFactors = (Finset.range k).image (Nat.nth Nat.Prime)}.Infinite := by
  sorry

/-- For $n=2$, the product $n(n+1)=6$ has prime divisors $2$ and $3$. -/
@[category test, AMS 11]
theorem mathoverflow_509588.test_two : (2 * (2 + 1) : ℕ).primeFactors = {2, 3} := by
  decide +kernel

end Mathoverflow509588
