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
# OEIS A403173

Maximum number of consecutive composite integers in the $n$-th prime gap whose product is
prime-complete, or $0$ if no such product exists.

An integer greater than $1$ is prime-complete if its distinct prime divisors comprise all primes
from $2$ through its greatest prime divisor.

*References:*
- [OEIS A403173](https://oeis.org/A403173)
- [OEIS A055932](https://oeis.org/A055932)
-/

@[expose] public section

namespace OeisA403173

/--
An integer $n > 1$ is prime-complete if every prime at most its greatest prime factor divides it.
-/
def PrimeComplete (n : ℕ) : Prop :=
  1 < n ∧ ∀ p : ℕ, p.Prime → p ≤ n.maxPrimeFac → p ∣ n

/-- $720 = 8 \cdot 9 \cdot 10$ is prime-complete. -/
@[category test, AMS 11]
theorem primeComplete_720 : PrimeComplete 720 := by
  refine ⟨by norm_num, ?_⟩
  intro p hp hle
  have hmax : Nat.maxPrimeFac 720 = 5 := by decide +kernel
  rw [hmax] at hle
  have h2 := hp.two_le
  interval_cases p <;> first | exact absurd hp (by decide) | decide +kernel

/--
Conjecture: $a(n) \le 4$ for all $n$. Equivalently, no product of five or more consecutive
composite integers is prime-complete.
-/
@[category research open, AMS 11]
theorem le_four :
    ¬ ∃ m k : ℕ, 1 ≤ m ∧ 5 ≤ k ∧ (∀ i < k, ¬ (m + i).Prime ∧ 1 < m + i) ∧
      PrimeComplete (∏ i ∈ Finset.range k, (m + i)) := by
  sorry

end OeisA403173
