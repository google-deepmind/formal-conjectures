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
# Numbers $k$ Dividing $\sigma(k) - 1$

Let $\sigma(k)$ be the sum of the positive divisors of $k$. For $k = 1$, the only positive divisor is $1$, so $\sigma(1) = 1$ and $1 \mid 0$. If $k$ is
prime, then $\sigma(k) = k + 1$, so $k \mid \sigma(k) - 1$. It is an open question whether the converse holds:
whether every $k$ with $k \mid \sigma(k) - 1$ is $1$ or prime. In particular, a quasiperfect number
(a solution of $\sigma(k) = 2k + 1$) would be a composite counterexample.

*References:*
- [APP] A. Anavi, P. Pollack and C. Pomerance, *On congruences of the form
  $\sigma(n) \equiv a \pmod n$*.
  [math.dartmouth.edu](https://math.dartmouth.edu/~carlp/sigmacongruence.pdf)
-/

@[expose] public section

namespace SigmaDivisorMinusOne

open scoped ArithmeticFunction.sigma

/--
**Open question.** Is every $k \ge 1$ such that $k \mid \sigma(k) - 1$ equal to $1$ or prime?
See [APP], which studies composite solutions of $\sigma(k) \equiv 1 \pmod k$.
-/
@[category research open, question, AMS 11]
theorem sigma_sub_one_dvd_iff_prime_or_one :
    ∀ k : ℕ, 0 < k → k ∣ σ 1 k - 1 → k = 1 ∨ k.Prime := by
  sorry

/-- Every prime $p$ satisfies $p \mid \sigma(p) - 1$. -/
@[category test, AMS 11]
theorem prime_dvd_sigma_sub_one (p : ℕ) (hp : p.Prime) : p ∣ σ 1 p - 1 := by
  rw [ArithmeticFunction.sigma_one_apply, hp.divisors, Finset.sum_pair hp.ne_one.symm,
    Nat.add_sub_cancel_left]

/-- $1$ divides $\sigma(1) - 1$. -/
@[category test, AMS 11]
theorem one_dvd_sigma_sub_one : 1 ∣ σ 1 1 - 1 :=
  one_dvd _

/-- The composite number $4$ does not divide $\sigma(4) - 1 = 6$. -/
@[category test, AMS 11]
theorem not_four_dvd_sigma_sub_one : ¬ 4 ∣ σ 1 4 - 1 := by
  decide

/-- The composite number $9$ does not divide $\sigma(9) - 1 = 12$. -/
@[category test, AMS 11]
theorem not_nine_dvd_sigma_sub_one : ¬ 9 ∣ σ 1 9 - 1 := by
  decide

end SigmaDivisorMinusOne
