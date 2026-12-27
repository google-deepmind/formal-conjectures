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
# Mathoverflow 360496: A conjecture on primorials modulo $n$

Let $P_n = \prod_{k=1}^n p_k$ be the product of the first $n$ primes. Is it true that for every
integer $n > 1$ there are $k, m \in \{1, \ldots, n - 1\}$ such that
$P_n \equiv P_k \pmod n$ and $P_n \equiv -P_m \pmod n$? The asker verified this for all
$2 \le n \le 70000$ and noted that it holds trivially when $n$ is squarefree.

*References:*
- [mathoverflow/360496](https://mathoverflow.net/questions/360496)
-/

@[expose] public section

namespace Mathoverflow360496

/-- $P_n = \prod_{k=1}^n p_k$, the product of the first $n$ primes. -/
noncomputable def primorialProd (n : ℕ) : ℕ :=
  ∏ k ∈ Finset.range n, Nat.nth Nat.Prime k

/-- For every integer $n > 1$, are there $k, m \in \{1, \ldots, n - 1\}$ such that
$P_n \equiv P_k \pmod n$ and $P_n \equiv -P_m \pmod n$? -/
@[category research open, question, AMS 11]
theorem mathoverflow_360496 :
    ∀ n : ℕ, 1 < n →
      (∃ k : ℕ, 1 ≤ k ∧ k < n ∧ primorialProd n ≡ primorialProd k [MOD n]) ∧
        ∃ m : ℕ, 1 ≤ m ∧ m < n ∧ n ∣ primorialProd n + primorialProd m := by
  sorry

end Mathoverflow360496
