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
# OEIS A327969

The arithmetic derivative `arithDeriv n` of a natural number `n` is defined by
`arithDeriv 0 = 0`, `arithDeriv 1 = 0`, `arithDeriv p = 1` for prime `p`, and
`arithDeriv (m * n) = n * arithDeriv m + m * arithDeriv n`.

The function `primorialExp` (OEIS A276086) interprets the primorial base
digits of `n` as exponents of primorial factors. Specifically, if
`n = sum d_i * (i+1)#`, then `primorialExp n = product prime(i+1)^d_i`.

It is conjectured by Antti Karttunen that there exist natural numbers `n`
from which one cannot reach 0 using these two operations.

*References:*
- [OEIS A327969](https://oeis.org/A327969)
- [OEIS A003415](https://oeis.org/A003415)
- [OEIS A276086](https://oeis.org/A276086)
-/

@[expose] public section

namespace OeisA327969

/-- The arithmetic derivative of a natural number, given by
$n' = \sum_{p \mid n} v_p(n) \cdot n / p$. -/
def arithDeriv (n : ℕ) : ℕ :=
  n.primeFactors.sum fun p => n.factorization p * (n / p)

/-- The primorial base exp-function (OEIS A276086): the primorial base digits of $n$
become the exponents of the successive primes. -/
noncomputable def primorialExp (n : ℕ) : ℕ :=
  go n 0
where
  /-- Auxiliary recursion: `go m i` processes `m` starting at the `i`-th prime (0-based). -/
  go (m i : ℕ) : ℕ :=
    if m = 0 then 1
    else
      let p := Nat.nth Nat.Prime i
      p ^ (m % p) * go (m / p) (i + 1)
  termination_by m
  decreasing_by
    have hp : 2 ≤ Nat.nth Nat.Prime i := (Nat.prime_nth_prime i).two_le
    exact Nat.div_lt_self (Nat.pos_of_ne_zero (by assumption)) (by omega)

/-- Inductive type defining reachability from `n` to 0. -/
inductive CanReach : ℕ → ℕ → Prop
  | start (n : ℕ) : CanReach n n
  | deriv {n m : ℕ} : CanReach n m → CanReach n (arithDeriv m)
  | pexp {n m : ℕ} : CanReach n m → CanReach n (primorialExp m)

/--
Conjecture: There exists a natural number `n` such that 0 is not reachable
from `n` via the arithmetic derivative or the primorial exponent function.
Examples suggested by Karttunen include 128 and 3125.
-/
@[category research open, AMS 11]
theorem conjecture_existence_of_unreachable_numbers :
    ∃ n : ℕ, ¬ CanReach n 0 := by
  sorry

end OeisA327969
