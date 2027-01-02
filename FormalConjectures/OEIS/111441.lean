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
# OEIS A111441

Let $p_i$ be the $i$-th prime. We define the sequence $a(n)$ as the values $k$ such that $k$ divides
the sum of the squares of the first $k$ primes, i.e., $k \mid \sum_{i=0}^{k-1} p_i^2$.
It is conjectured that there are no terms in this sequence that are 3 or 9 modulo 12.

*References:*
- [OEIS A111441](https://oeis.org/A111441)
-/

@[expose] public section

namespace OeisA111441

/--
The condition $k \mid \sum_{i=0}^{k-1} p_i^2$ where $p_i$ is the $i$-th prime.
The indices are 0-based, so $p_0=2, p_1=3, \dots$.
-/
noncomputable def sum_squares_first_k_primes (k : ℕ) : ℕ :=
  (Finset.range k).sum (fun i => (Nat.nth Nat.Prime i) ^ 2)

/--
Conjecture: There are no terms $k$ in the sequence A111441 such that $k \equiv 3 \pmod{12}$
or $k \equiv 9 \pmod{12}$.
-/
@[category research open, AMS 11]
theorem no_term_three_or_nine_mod_twelve :
    ∀ k : ℕ, 0 < k → k ∣ sum_squares_first_k_primes k → k % 12 ≠ 3 ∧ k % 12 ≠ 9 := by
  sorry

end OeisA111441
