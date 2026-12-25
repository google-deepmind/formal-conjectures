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
# Primorial primes of the form $p_n\# + 1$

The primorial numbers are the products of the first $n$ primes:
$p_n\# = \prod_{k=1}^n p_k$, with $p_0\# = 1$. This file formalizes the conjecture that
infinitely many numbers of the form $p_n\# + 1$ are prime.

*References:*
- [A002110](https://oeis.org/A002110)
-/

@[expose] public section

namespace OeisA2110

/-- The product of the first $n$ primes, with the empty product equal to $1$. -/
def primorial (n : ℕ) : ℕ :=
  List.prod (List.take n (List.filter (fun m => decide (Nat.Prime m))
    (List.range (2 ^ (n + 1) + 1))))

@[category test, AMS 11]
theorem primorial_zero : primorial 0 = 1 := by decide

@[category test, AMS 11]
theorem primorial_one : primorial 1 = 2 := by decide

@[category test, AMS 11]
theorem primorial_two : primorial 2 = 6 := by decide

@[category test, AMS 11]
theorem primorial_three : primorial 3 = 30 := by decide

@[category test, AMS 11]
theorem primorial_four : primorial 4 = 210 := by decide

/--
Conjecture: There are infinitely many prime numbers of the form $p_n\# + 1$, where
$p_n\# = \prod_{k=1}^n p_k$ denotes the product of the first $n$ primes.
-/
@[category research open, AMS 11]
theorem conjecture : Set.Infinite {q : ℕ | q.Prime ∧ ∃ n : ℕ, q = primorial n + 1} := by
  sorry

end OeisA2110
