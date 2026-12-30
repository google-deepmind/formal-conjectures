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
# OEIS A093931

The sequence $a(n)$ is defined by $a(1) = 3$ and, for $n > 1$, $a(n)$ is the smallest odd prime not
already in the sequence such that $a(n) - a(n-1)$ is twice a prime.
It is asked whether every odd prime appears in this sequence.

*References:*
- [OEIS A093931](https://oeis.org/A093931)
-/

@[expose] public section

namespace OeisA093931

/--
`IsGreedy a` says that `a`, indexed from `0`, is the greedy sequence of OEIS A093931:
`a 0 = 3`, every term is an odd prime, the terms are pairwise distinct, each difference of
consecutive terms is twice a prime (differences may be negative), and each next term is the
smallest odd prime with these properties that has not appeared earlier.
-/
def IsGreedy (a : ℕ → ℕ) : Prop :=
  a 0 = 3 ∧
  (∀ n, (a n).Prime ∧ a n ≠ 2) ∧
  Function.Injective a ∧
  (∀ n, ∃ p : ℕ, p.Prime ∧ (a (n + 1) : ℤ) - (a n : ℤ) = 2 * (p : ℤ)) ∧
  ∀ n q, q.Prime → q ≠ 2 → (∀ i ≤ n, a i ≠ q) →
    (∃ p : ℕ, p.Prime ∧ (q : ℤ) - (a n : ℤ) = 2 * (p : ℤ)) → a (n + 1) ≤ q

/--
Open question: every odd prime appears in the greedy sequence A093931.
-/
@[category research open, AMS 11]
theorem every_odd_prime_appears :
    ∃ a : ℕ → ℕ, IsGreedy a ∧ ∀ q : ℕ, q.Prime → q ≠ 2 → ∃ n, a n = q := by
  sorry

end OeisA093931
