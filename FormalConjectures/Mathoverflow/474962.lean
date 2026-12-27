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
# Mathoverflow 474962: Infinite sequences of primes satisfying a recursion

Let $p_1 \ge 5$ be a given prime. Does there exist an infinite sequence of primes $q_k$
such that $p_{k+1} = 2p_k + q_k$ is prime and $q_k < p_k$ for every $k \ge 1$?
The main statement asks whether this holds for every such starting prime. Variants drop the bound
on $q_k$ and replace the multiplier $2$ by an arbitrary positive even integer $N$.
The sequences below are indexed starting at $0$.

*References:*
- [mathoverflow/474962](https://mathoverflow.net/questions/474962).
- Asked by [*Janko Bracic*](https://mathoverflow.net/users/64556/janko-bracic).
-/

@[expose] public section

namespace Mathoverflow474962

/-- For every prime starting value at least $5$, is there an infinite sequence of primes with
$p_{k+1} = 2p_k + q_k$, where $q_k < p_k$ is prime? -/
@[category research open, question, AMS 11]
theorem mathoverflow_474962 :
    ∀ s : ℕ, s.Prime → 5 ≤ s →
      ∃ p q : ℕ → ℕ, p 0 = s ∧
        ∀ k : ℕ, (q k).Prime ∧ q k < p k ∧
          p (k + 1) = 2 * p k + q k ∧ (p (k + 1)).Prime := by
  sorry

/-- Does such a sequence exist for every prime starting value at least $5$ if the condition
$q_k < p_k$ is omitted? -/
@[category research open, question, AMS 11]
theorem mathoverflow_474962.variants.unrestricted :
    ∀ s : ℕ, s.Prime → 5 ≤ s →
      ∃ p q : ℕ → ℕ, p 0 = s ∧
        ∀ k : ℕ, (q k).Prime ∧
          p (k + 1) = 2 * p k + q k ∧ (p (k + 1)).Prime := by
  sorry

/-- Does such a sequence with $q_k < p_k$ exist when the recursion is
$p_{k+1} = N p_k + q_k$, for every positive even integer $N$ and every prime starting value
at least $5$?

The answer is no. For $N = 12$ and starting prime $s = 5$, the only primes below $s$ are $2$
and $3$, so the first step gives $12 \cdot 5 + 2 = 62$ or $12 \cdot 5 + 3 = 63$, both
composite. -/
@[category research solved, question, AMS 11]
theorem mathoverflow_474962.variants.even_multiplier :
    ¬ ∀ N : ℕ, 0 < N → Even N →
      ∀ s : ℕ, s.Prime → 5 ≤ s →
        ∃ p q : ℕ → ℕ, p 0 = s ∧
          ∀ k : ℕ, (q k).Prime ∧ q k < p k ∧
            p (k + 1) = N * p k + q k ∧ (p (k + 1)).Prime := by
  sorry

end Mathoverflow474962
