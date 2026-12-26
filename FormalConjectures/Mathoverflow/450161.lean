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
# Mathoverflow 450161: Numbers $n! + 1$ with boundedly many prime factors

It is conjectured that there are infinitely many primes of the form $n! + 1$. Iwaniec showed
that $n^2 + 1$ is a product of at most two primes for infinitely many $n$. The question asks
whether an analogous result holds for $n! + 1$, in particular whether there is a fixed bound on
$\omega(n! + 1)$ for infinitely many $n$, where $\omega$ counts distinct prime factors.

*References:*
- [mathoverflow/450161](https://mathoverflow.net/questions/450161).
- [OEIS A002583](https://oeis.org/A002583).
-/

@[expose] public section

namespace Mathoverflow450161

/-- Is there a constant $K$ such that $n! + 1$ has at most $K$ distinct prime factors for
infinitely many $n$? -/
@[category research open, question, AMS 11]
theorem mathoverflow_450161 :
    ∃ K : ℕ,
      {n : ℕ | ArithmeticFunction.cardDistinctFactors (n.factorial + 1) ≤ K}.Infinite := by
  sorry

/-- Is there a constant $K$ such that $n! + 1$ has at most $K$ prime factors, counted with
multiplicity, for infinitely many $n$? -/
@[category research open, question, AMS 11]
theorem mathoverflow_450161.variants.with_multiplicity :
    ∃ K : ℕ, {n : ℕ | ArithmeticFunction.cardFactors (n.factorial + 1) ≤ K}.Infinite := by
  sorry

/-- Is $n! + 1$ a product of at most two primes, counted with multiplicity, for infinitely
many $n$? -/
@[category research open, question, AMS 11]
theorem mathoverflow_450161.variants.at_most_two :
    {n : ℕ | ArithmeticFunction.cardFactors (n.factorial + 1) ≤ 2}.Infinite := by
  sorry

end Mathoverflow450161
