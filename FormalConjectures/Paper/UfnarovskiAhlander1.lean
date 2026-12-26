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
# Composite numbers whose arithmetic derivative iterates reach zero

The arithmetic derivative is determined by $p' = 1$ for primes $p$ and the Leibniz rule.
For $n = \prod p_i^{e_i}$ it equals $n' = \sum_i e_i \, n / p_i$, with $0' = 1' = 0$.

Conjecture 1 of Ufnarovski and Åhlander states that there are infinitely many composite $n$
for which the iterates $n^{(k)}$ become $0$ for sufficiently large $k$. Since $0' = 0$,
"sufficiently large" is the same as "for some $k$".

*References:*
- A. Ufnarovski and B. Åhlander, *How to differentiate a number*,
  J. Integer Seq. 6 (2003), Article 03.3.4, Conjecture 1.
- [A003415](https://oeis.org/A003415)
-/

@[expose] public section

namespace UfnarovskiAhlander1

open Finset

/-- The arithmetic derivative $n' = \sum_{p \mid n} v_p(n) \cdot n / p$. -/
def arithDeriv (n : ℕ) : ℕ := ∑ p ∈ n.primeFactors, n.factorization p * (n / p)

/-- Conjecture 1 (Ufnarovski–Åhlander 2003): infinitely many composite $n$ have some iterate
of the arithmetic derivative equal to $0$. -/
@[category research open, AMS 11]
theorem infinitely_many_composites_reach_zero :
    {n : ℕ | 1 < n ∧ ¬ n.Prime ∧ ∃ k, arithDeriv^[k] n = 0}.Infinite := by
  sorry

/-- Sanity check: $0$ is absorbing, so $0^{(k)} = 0$ for all $k$. -/
@[category test, AMS 11]
theorem iterate_zero (k : ℕ) : arithDeriv^[k] 0 = 0 :=
  Function.iterate_fixed (by simp [arithDeriv]) k

end UfnarovskiAhlander1
