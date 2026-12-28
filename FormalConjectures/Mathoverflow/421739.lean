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
# Mathoverflow 421739: Primes formed by concatenating an even integer and its successor

For a nonnegative integer $x$, concatenate the decimal representations of $x$ and $x+1$. For
example, $2$ gives $23$ and $10$ gives $1011$. The question asks whether infinitely many primes
arise in this way when $x$ is even.

*References:*
- [mathoverflow/421739](https://mathoverflow.net/questions/421739).
- Asked by [*Seven9*](https://mathoverflow.net/users/78173/seven9).
-/

@[expose] public section

namespace Mathoverflow421739

/-- The decimal concatenation of $x$ and $x+1$. -/
def concatSuccessor (x : ℕ) : ℕ :=
  x * 10 ^ (Nat.digits 10 (x + 1)).length + (x + 1)

/-- Are there infinitely many primes obtained by concatenating an even nonnegative integer
$x$ with $x+1$ in decimal notation? -/
@[category research open, question, AMS 11]
theorem mathoverflow_421739 :
    {p : ℕ | p.Prime ∧ ∃ x : ℕ, Even x ∧ concatSuccessor x = p}.Infinite := by
  sorry

@[category test, AMS 11]
theorem concat_examples : concatSuccessor 2 = 23 ∧ concatSuccessor 10 = 1011 := by
  decide +kernel

end Mathoverflow421739
