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
# Prime numbers and dynamics of the polynomial `x ^ 2 - 1`

For `n ≥ 2`, let `P(n)` be the set of all prime divisors of the integers in the sequence
`n, n ^ 2 - 1, (n ^ 2 - 1) ^ 2 - 1, …`. Penkov and Stoll ask whether `P(n)` determines `n`
uniquely among integers that are not of the form `m ^ 2 - 1` with `m ≥ 2`. The question comes from
the structure theory of infinite-dimensional Lie algebras. They show that the sets `P(n)` separate
all such admissible seeds up to `2 ^ 29` (Theorem 3.3, with the restricted meaning of separation in
Definition 3.1). The restriction on the seeds matters: for instance `P(2) = P(3)`, since
`3 = 2 ^ 2 - 1` and each prime dividing the initial term recurs two steps later.

*Reference:* [arxiv/2502.11929](https://arxiv.org/abs/2502.11929)
**Prime numbers and dynamics of the polynomial $x^2-1$**
by *Ivan Penkov, Michael Stoll*
-/

@[expose] public section

namespace Arxiv.«2502.11929»

/-- The set `P(n)` of primes dividing some term of the orbit `n, n ^ 2 - 1, (n ^ 2 - 1) ^ 2 - 1, …`
of `n` under `x ↦ x ^ 2 - 1`. -/
def primeDivisorsOfOrbit (n : ℕ) : Set ℕ :=
  {p | p.Prime ∧ ∃ k : ℕ, p ∣ (fun x : ℕ ↦ x ^ 2 - 1)^[k] n}

/-- Question 1.1 of Penkov and Stoll: is it true that for all `n, m ≥ 2` that are not of the form
`a ^ 2 - 1` with `a ≥ 2`, `P(n) = P(m)` implies `n = m`? A negative answer would negate the whole
universal statement. -/
@[category research open, question, AMS 11 37]
theorem primeDivisorsOfOrbit_injective :
    ∀ n m : ℕ, 2 ≤ n → 2 ≤ m → (¬ ∃ a : ℕ, 2 ≤ a ∧ n = a ^ 2 - 1) →
      (¬ ∃ a : ℕ, 2 ≤ a ∧ m = a ^ 2 - 1) →
      primeDivisorsOfOrbit n = primeDivisorsOfOrbit m → n = m := by
  sorry

end Arxiv.«2502.11929»
