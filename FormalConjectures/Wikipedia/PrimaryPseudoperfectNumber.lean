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
# Primary pseudoperfect numbers

A positive integer $N$ is a **primary pseudoperfect number** if
$$\frac{1}{N} + \sum_{p \mid N} \frac{1}{p} = 1,$$
where the sum runs over the distinct prime divisors of $N$ (\`OEIS A054377\`). Equivalently,
$1 + \sum_{p \mid N} N / p = N$.

The known primary pseudoperfect numbers are
$2, 6, 42, 1806, 47058, 2214502422, 52495396602, \dots$
They arise in Erdős Problem 313, and the infinitude of primary pseudoperfect numbers is formalized
in \`FormalConjectures/ErdosProblems/313.lean\`. It is not known whether any odd primary
pseudoperfect number exists.

*References:*
- [Wikipedia, Primary pseudoperfect number](https://en.wikipedia.org/wiki/Primary_pseudoperfect_number)
- [OEIS A054377](https://oeis.org/A054377)
- [erdosproblems.com/313](https://www.erdosproblems.com/313)
- Butske, W., Jaje, L. M. and Mayernik, D. R. (1999). *On the equation $\sum_{p \mid N} 1/p + 1/N = 1$,
  pseudoperfect numbers, and partially weighted graphs*, Math. Comp. 69, 407–420.
-/

@[expose] public section

namespace PrimaryPseudoperfectNumber

/--
A *primary pseudoperfect number* is an integer $N > 1$ such that
$\frac{1}{N} + \sum_{p \mid N} \frac{1}{p} = 1$, where the sum is over the distinct prime
divisors of $N$.
-/
def IsPrimaryPseudoperfect (N : ℕ) : Prop :=
  1 < N ∧ (1 : ℚ) / N + ∑ p ∈ N.primeFactors, (1 : ℚ) / p = 1

instance (N : ℕ) : Decidable (IsPrimaryPseudoperfect N) :=
  inferInstanceAs (Decidable (1 < N ∧ (1 : ℚ) / N + ∑ p ∈ N.primeFactors, (1 : ℚ) / p = 1))

/--
**Odd primary pseudoperfect numbers.** Is there an odd primary pseudoperfect number?
The formal statement below is the existence question.
-/
@[category research open, question, AMS 11]
theorem exists_odd_primary_pseudoperfect : ∃ N : ℕ, Odd N ∧ IsPrimaryPseudoperfect N := by
  sorry

/-- $2$ is primary pseudoperfect: $1/2 + 1/2 = 1$. -/
@[category test, AMS 11]
theorem isPrimaryPseudoperfect_two : IsPrimaryPseudoperfect 2 := by
  decide +kernel

/-- $6 = 2 \cdot 3$ is primary pseudoperfect: $1/6 + 1/2 + 1/3 = 1$. -/
@[category test, AMS 11]
theorem isPrimaryPseudoperfect_six : IsPrimaryPseudoperfect 6 := by
  decide +kernel

/-- $42 = 2 \cdot 3 \cdot 7$ is primary pseudoperfect: $1/42 + 1/2 + 1/3 + 1/7 = 1$. -/
@[category test, AMS 11]
theorem isPrimaryPseudoperfect_fortyTwo : IsPrimaryPseudoperfect 42 := by
  decide +kernel

/-- $30 = 2 \cdot 3 \cdot 5$ is not primary pseudoperfect:
$1/30 + 1/2 + 1/3 + 1/5 = 32/30 \ne 1$. -/
@[category test, AMS 11]
theorem not_isPrimaryPseudoperfect_thirty : ¬ IsPrimaryPseudoperfect 30 := by
  decide +kernel

/-- The only primary pseudoperfect numbers up to $50$ are $2$, $6$ and $42$. -/
@[category test, AMS 11]
theorem isPrimaryPseudoperfect_le_fifty (N : ℕ) (hN : N ≤ 50) :
    IsPrimaryPseudoperfect N ↔ N = 2 ∨ N = 6 ∨ N = 42 := by
  revert N
  decide +kernel

end PrimaryPseudoperfectNumber
