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
# Mathoverflow 401841

Are there infinitely many integers $n$ such that $n! - 1$ and $n! + 1$ are both prime numbers? 
These are known as factorial primes of the form $n! \pm 1$.

*References:*
- [mathoverflow/401841](https://mathoverflow.net/questions/401841), asked by user 
  [*Kai Gu*](https://mathoverflow.net/users/340150/kai-gu).
-/

@[expose] public section

namespace Mathoverflow401841

/-- The set of integers $n$ such that $n! - 1$ and $n! + 1$ are both prime is infinite. -/
@[category research open, question, AMS 11]
theorem mathoverflow_401841 :
    Set.Infinite {n : ℕ | Nat.Prime (n.factorial - 1) ∧ Nat.Prime (n.factorial + 1)} := by
  sorry

/-- Test case: $n = 3$, $3! - 1 = 5$ (prime) and $3! + 1 = 7$ (prime). -/
@[category test, AMS 11]
theorem test_n_three :
    Nat.Prime (Nat.factorial 3 - 1) ∧ Nat.Prime (Nat.factorial 3 + 1) := by
  constructor <;> decide

end Mathoverflow401841
