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
# OEIS A139555

Let $a(n)$ be the number of prime powers $k \leq n$, including $1$, that are coprime to $n$.
It is conjectured that $a(n) < \varphi(n)$ for every $n > 60$.

*References:*
- [OEIS A139555](https://oeis.org/A139555)
-/

@[expose] public section

namespace OeisA139555

open Classical in
/-- The number of $k \in \{1, \dots, n\}$ coprime to $n$ equal to $1$ or a prime power. -/
noncomputable def a (n : ℕ) : ℕ :=
  ((Finset.Icc 1 n).filter fun k => (k = 1 ∨ IsPrimePow k) ∧ Nat.Coprime k n).card

/-- For every $n > 60$, $a(n)$ is less than Euler[object Object]$ phi
and coprime to $n$. -/
@[category research open, AMS 11]
theorem coprime_prime_powers_lt_totient :
    ∀ n : ℕ, 60 < n → a n < Nat.totient n := by
  sorry

/-- For $n = 1$, the only counted integer is $1$. -/
@[category test, AMS 11]
theorem a_one : a 1 = 1 := by
  classical
  simp [a]
  rw [Finset.filter_true_of_mem (by simp)]
  rfl

end OeisA139555
