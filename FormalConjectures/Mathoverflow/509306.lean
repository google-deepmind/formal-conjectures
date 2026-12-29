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
# Mathoverflow 509306

Euclid-Carmichael numbers are Carmichael numbers of the form $N = \prod_{i=1}^n p_i^{a_i} + 1$, where $p_i$ is the $i$-th prime.
The question asks whether there exists a Carmichael number $N$ such that $N-1$ is the product of powers (with exponents $\geq 1$) of the first 12 primes $\{2, 3, 5, 7, 11, 13, 17, 19, 23, 29, 31, 37\}$.

*References:*
- [mathoverflow/509306](https://mathoverflow.net/questions/509306), asked by user
  [*HermannSW*](https://mathoverflow.net/users/484554/hermannsw).
-/

@[expose] public section

namespace Mathoverflow509306

/--
Does there exist a Carmichael number $N$ such that the set of prime factors of $N-1$ is exactly 
the set of the first 12 primes?
-/
@[category research open, question, AMS 11]
theorem mathoverflow_509306 :
    ∃ m : ℕ, Nat.IsCarmichael (m + 1) ∧ m.primeFactors = {2, 3, 5, 7, 11, 13, 17, 19, 23, 29, 31, 37} := by
  sorry

end Mathoverflow509306
