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
# Bi-twin primes

A *bi-twin chain* of length $k + 1$ is a sequence
$$n - 1,\ n + 1,\ 2n - 1,\ 2n + 1,\ \dots,\ 2^k n - 1,\ 2^k n + 1$$
of natural numbers in which every term is prime. For $k = 1$ this gives the four primes
$n - 1, n + 1, 2n - 1, 2n + 1$, and such an $n$ is called a *bi-twin prime*. The first few
bi-twin primes are
$$6,\ 30,\ 660,\ 810,\ 2130,\ 2550,\ 3330,\ 3390,\ 5850,\ 6270.$$
The pairs $(n - 1, n + 1)$ and $(2n - 1, 2n + 1)$ are twin prime pairs, while
$n - 1, 2n - 1$ and $n + 1, 2n + 1$ are Cunningham chains of the first and second kind.

As for twin primes and Cunningham chains of fixed length, it is not known whether there are
infinitely many bi-twin primes (this would follow from Dickson's conjecture, or from the
prime $k$-tuple conjecture).

*References:*
- [Wikipedia, Bi-twin chain](https://en.wikipedia.org/wiki/Bi-twin_chain)
- [OEIS A066388](https://oeis.org/A066388)
- [Prime Pages, Bi-twin chain](https://t5k.org/glossary/page.php?sort=BiTwinChain)
-/

@[expose] public section

namespace BiTwinPrime

/--
A *bi-twin prime* is a natural number $n$ such that $n - 1$, $n + 1$, $2n - 1$ and $2n + 1$
are all prime.
-/
def IsBiTwinPrime (n : ℕ) : Prop :=
  (n - 1).Prime ∧ (n + 1).Prime ∧ (2 * n - 1).Prime ∧ (2 * n + 1).Prime

/--
**Bi-twin prime question.** Are there infinitely many bi-twin primes, i.e. numbers $n$ such that
$n - 1$, $n + 1$, $2n - 1$ and $2n + 1$ are all prime?
-/
@[category research open, question, AMS 11]
theorem infinite_biTwinPrimes : {n : ℕ | IsBiTwinPrime n}.Infinite := by
  sorry

/-- $6$ is a bi-twin prime: $5$, $7$, $11$ and $13$ are prime. -/
@[category test, AMS 11]
theorem isBiTwinPrime_six : IsBiTwinPrime 6 := by
  refine ⟨?_, ?_, ?_, ?_⟩ <;> norm_num

/-- $30$ is a bi-twin prime: $29$, $31$, $59$ and $61$ are prime. -/
@[category test, AMS 11]
theorem isBiTwinPrime_thirty : IsBiTwinPrime 30 := by
  refine ⟨?_, ?_, ?_, ?_⟩ <;> norm_num

/-- $12$ is not a bi-twin prime, since $2 \cdot 12 - 1 = 23$ is prime but $2 \cdot 12 + 1 = 25$ is not. -/
@[category test, AMS 11]
theorem not_isBiTwinPrime_twelve : ¬ IsBiTwinPrime 12 := by
  rintro ⟨-, -, -, h⟩
  norm_num at h

/-- $4$ is not a bi-twin prime, since $2 \cdot 4 + 1 = 9$ is not prime. -/
@[category test, AMS 11]
theorem not_isBiTwinPrime_four : ¬ IsBiTwinPrime 4 := by
  rintro ⟨-, -, -, h⟩
  norm_num at h

end BiTwinPrime
