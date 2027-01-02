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
# OEIS A222295

A222295 gives the conjectured number of Fibonacci numbers whose binary representation has exactly
$n$ digits equal to $1$. It is conjectured that this number is finite for every $n$.

*References:*
- [OEIS A222295](https://oeis.org/A222295)
-/

@[expose] public section

namespace OeisA222295

/-- For every $n$, only finitely many Fibonacci numbers have exactly $n$ ones in binary. -/
@[category research open, AMS 11]
theorem finite_fib_binary_weight :
    ∀ n : ℕ, {m : ℕ | (∃ k : ℕ, Nat.fib k = m) ∧ (Nat.digits 2 m).count 1 = n}.Finite := by
  sorry

/-- The Fibonacci number $F_5 = 5$ has two ones in binary. -/
@[category test, AMS 11]
theorem fib_five_binary_weight : (Nat.digits 2 (Nat.fib 5)).count 1 = 2 := by
  decide

end OeisA222295
