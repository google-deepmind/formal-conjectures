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
# Deterministic methods to find primes

This file formulates a question raised by the Polymath 4 project on algorithms to find primes
in their paper "Deterministic methods to find primes".
In particular, it asks whether there exists a deterministic polynomial-time algorithm
that can find a prime between $N$ and $2N$, or larger than $N$.

A randomized algorithm which is polynomial-time can be obtained
by testing random numbers in the interval $[N, 2N]$ for primality.
Possibilities suggested in the paper that would result in a deterministic polynomial-time algorithm include proving strong bounds on prime gaps such as Cramér's conjecture,
or showing that $P = NP$ and using this to perform binary search on
subintervals for the presence of a prime.

We ask for a polynomial-time computable function $f : \mathbb{N} \to \mathbb{N}$ that outputs
such a prime. `BitstringEncoding` encodes natural numbers in binary, so the time bound is
polynomial in $\log N$.

## TODO

This file currently does not formulate Conjecture 1.1 from the Polymath 4 paper regarding
an algorithm for this problem with a specific exponential time bound.
In order to formulate this conjecture, some more careful specification of the model of computation
would be needed

*References:*
- D.H.J. Polymath, *Deterministic methods to find primes*, Math. Comp. 81 (2012), 1233–1246.
  [arXiv:1009.3956, §1](https://arxiv.org/pdf/1009.3956#page=1)
-/

@[expose] public section

namespace Arxiv.«1009.3956»

open ComplexityTheory

/--
**Deterministic prime finding**: Is there a deterministic polynomial-time algorithm that, given
$N \ge 1$, outputs a prime $p$ with $N < p \le 2N$?

Such a prime exists by Bertrand's postulate. The value of $f(0)$ is unconstrained, since
$(0, 0]$ contains no prime.

*Reference:* [arXiv:1009.3956, §1](https://arxiv.org/pdf/1009.3956#page=1) -/
@[category research open, question, AMS 11 68]
theorem exists_isPolyTime_prime_between :
    ∃ f : ℕ → ℕ, IsPolyTime f ∧ ∀ n, 0 < n → n < f n ∧ f n ≤ 2 * n ∧ (f n).Prime := by
  sorry

/--
**Deterministic prime finding, unbounded version**: Is there a deterministic polynomial-time
algorithm that, given $N$, outputs a prime larger than $N$?

The output of a polynomial-time algorithm has polynomially many bits, so the prime is at most
$2^{\log^{O(1)} N}$.

*Reference:* [arXiv:1009.3956, §1](https://arxiv.org/pdf/1009.3956#page=1) -/
@[category research open, question, AMS 11 68]
theorem exists_isPolyTime_prime_gt :
    ∃ f : ℕ → ℕ, IsPolyTime f ∧ ∀ n, n < f n ∧ (f n).Prime := by
  sorry

/-- Whether the interval $[a, b]$ contains a prime. -/
def intervalContainsPrime (x : ℕ × ℕ) : Bool :=
  decide (∃ p ∈ Finset.Icc x.1 x.2, p.Prime)

/--
**Deciding whether an interval contains a prime**: Can one decide in polynomial time whether a
given interval $[a, b]$ contains a prime?

This problem is in NP, since primality testing is in P. A polynomial-time decision procedure
would give polynomial-time prime finding by binary search on $[N, 2N]$.

*Reference:* [arXiv:1009.3956, §1](https://arxiv.org/pdf/1009.3956#page=2) -/
@[category research open, question, AMS 11 68]
theorem isPolyTime_intervalContainsPrime : IsPolyTime intervalContainsPrime := by
  sorry

end Arxiv.«1009.3956»
