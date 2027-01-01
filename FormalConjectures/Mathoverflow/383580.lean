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
# Mathoverflow 383580: A question related to Artin's conjecture

Given an integer $n \ge 1$ which is not a square, does there exist a prime number $p$ for which
$n$ is a primitive root modulo $p$? If $n$ is a square then $n$ is not a primitive root modulo
any odd prime. Artin's conjecture predicts infinitely many such primes, but the question asks
whether even the existence of one such prime is known for every nonsquare $n$.

Note that every odd $n$ is congruent to $1$ modulo $2$, and $1$ generates
$(\mathbb{Z}/2\mathbb{Z})^\times$, so $p = 2$ witnesses the statement for every odd $n$.
The open content is therefore the case of even nonsquare $n$.

*References:*
- [mathoverflow/383580](https://mathoverflow.net/questions/383580)
-/

@[expose] public section

namespace Mathoverflow383580

/-- For every integer $n \ge 1$ that is not a square, is there a prime $p$ such that $n$ is a
primitive root modulo $p$? -/
@[category research open, question, AMS 11]
theorem mathoverflow_383580 :
    ∀ n : ℕ, 1 ≤ n → ¬ IsSquare n →
      ∃ p : ℕ, p.Prime ∧ orderOf (n : ZMod p) = p - 1 := by
  sorry

end Mathoverflow383580
