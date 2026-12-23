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
# The Catalan–Dickson Conjecture

For a natural number $n$, its *aliquot sum* $s(n)$ is the sum of its proper positive divisors:
$$
  s(n) = \sum_{d \mid n,\, d < n} d.
$$
The *aliquot sequence* starting at $n$ is defined recursively by $a_0 = n$ and $a_{k+1} = s(a_k)$
for all $k \ge 0$ (with $s(0) = 0$).

In 1888, Eugène Charles Catalan conjectured that every aliquot sequence terminates at a prime
(and hence at $0$) or becomes periodic (reaching a perfect number, an amicable pair, or a
sociable cycle). In 1913, Leonard Eugene Dickson refined this to the statement that every aliquot
sequence is bounded—equivalently, eventually periodic. The smallest starting value whose
eventual behavior remains unknown is $n = 276$.

*References:*
- [Wikipedia: Catalan–Dickson conjecture](https://en.wikipedia.org/wiki/Catalan%E2%80%93Dickson_conjecture)
- [Wikipedia: Aliquot sequence](https://en.wikipedia.org/wiki/Aliquot_sequence)
-/

@[expose] public section

namespace CatalanDicksonConjecture

/-- The aliquot sum $s(n) = \sum_{d \mid n,\, d < n} d$ of a natural number $n$
(with $s(0) = 0$ since $0$ has no proper divisors in `Nat.properDivisors`). -/
def aliquotSum (n : ℕ) : ℕ :=
  ∑ d ∈ n.properDivisors, d

/-- The $k$-th term of the aliquot sequence starting at $n$, given by $a_0 = n$ and
$a_{k+1} = s(a_k)$. -/
def aliquotSeq (n : ℕ) (k : ℕ) : ℕ :=
  aliquotSum^[k] n

/--
**The Catalan–Dickson Conjecture** (Catalan 1888; Dickson 1913).

Every aliquot sequence $(a_k)_{k \ge 0}$ starting at a natural number $n$ is bounded.
-/
@[category research open, AMS 11]
theorem catalan_dickson_conjecture (n : ℕ) :
    ∃ B : ℕ, ∀ k : ℕ, aliquotSeq n k ≤ B := by
  sorry

/--
**Eventual periodicity form of the Catalan–Dickson Conjecture**.

Every aliquot sequence $(a_k)_{k \ge 0}$ is eventually periodic: there exist $k_0 \in \mathbb{N}$
and $p > 0$ such that $a_{k+p} = a_k$ for all $k \ge k_0$.
-/
@[category research open, AMS 11]
theorem catalan_dickson_conjecture.variants.eventually_periodic (n : ℕ) :
    ∃ k₀ p : ℕ, 0 < p ∧ ∀ k ≥ k₀, aliquotSeq n (k + p) = aliquotSeq n k := by
  sorry

/-- The aliquot sequence starting at $0$ is identically $0$. -/
@[category test, AMS 11]
theorem aliquotSeq_zero (k : ℕ) : aliquotSeq 0 k = 0 := by
  induction k with
  | zero => rfl
  | succ k ih =>
    rw [aliquotSeq, Function.iterate_succ_apply', ← aliquotSeq, ih]
    simp [aliquotSum]

/-- For every prime $p$, the aliquot sequence starting at $p$ reaches $1$ in one step and $0$ in
two steps. -/
@[category test, AMS 11]
theorem aliquotSeq_prime {p : ℕ} (hp : p.Prime) :
    aliquotSeq p 1 = 1 ∧ aliquotSeq p 2 = 0 := by
  have hs : aliquotSum p = 1 := by
    simp [aliquotSum, hp.properDivisors]
  have hs1 : aliquotSum 1 = 0 := by
    simp [aliquotSum]
  refine ⟨?_, ?_⟩
  · simpa [aliquotSeq] using hs
  · simp [aliquotSeq, Function.iterate_succ_apply', hs, hs1]

/-- The perfect number $6$ has constant aliquot sequence $6, 6, 6, \dots$. -/
@[category test, AMS 11]
theorem aliquotSeq_six (k : ℕ) : aliquotSeq 6 k = 6 := by
  have h6 : aliquotSum 6 = 6 := by decide
  induction k with
  | zero => rfl
  | succ k ih =>
    rw [aliquotSeq, Function.iterate_succ_apply', ← aliquotSeq, ih, h6]

/-- The amicable pair $(220, 284)$ gives a period-$2$ aliquot cycle. -/
@[category test, AMS 11]
theorem aliquotSeq_220 : aliquotSeq 220 1 = 284 ∧ aliquotSeq 220 2 = 220 := by
  decide

end CatalanDicksonConjecture
