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
# Mathoverflow 458309

Is there a semiprime strictly between $n^2$ and $(n+1)^2$ for every integer $n \geq 2$?
A semiprime is a product of two primes, counted with multiplicity. The case $n = 1$ is excluded
because the only integers strictly between $1$ and $4$ are the primes $2$ and $3$.

*References:*
- [mathoverflow/458309](https://mathoverflow.net/questions/458309), asked by user
  [*Egehan Güneş*](https://mathoverflow.net/users/516524/egehan-g%c3%bcne%c5%9f).
-/

@[expose] public section

namespace Mathoverflow458309

/-- For every $n \geq 2$, is there a semiprime strictly between $n^2$ and $(n+1)^2$? -/
@[category research open, question, AMS 11]
theorem mathoverflow_458309 :
    ∀ n : ℕ, 2 ≤ n → ∃ m : ℕ, n ^ 2 < m ∧ m < (n + 1) ^ 2 ∧ m.IsSemiprime := by
  sorry

/-- There is no semiprime strictly between $1^2$ and $2^2$. -/
@[category test, AMS 11]
theorem no_semiprime_one :
    ¬ ∃ m : ℕ, 1 ^ 2 < m ∧ m < (1 + 1) ^ 2 ∧ m.IsSemiprime := by
  rintro ⟨m, h1, h2, hm⟩
  have : m = 2 ∨ m = 3 := by omega
  rcases this with rfl | rfl
  · have h := hm.2
    rw [ArithmeticFunction.cardFactors_apply_prime Nat.prime_two] at h
    omega
  · have h := hm.2
    rw [ArithmeticFunction.cardFactors_apply_prime Nat.prime_three] at h
    omega

end Mathoverflow458309
