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
# Mathoverflow 131973

Is it true that a prime $p$ divides
$$1^1 + 2^2 + 3^3 + \cdots + (p-1)^{p-1}$$
if and only if $p \in \{17, 19\}$?

The heuristic expectation is that there are infinitely many such primes, but $17$ and $19$ are
the only known ones.

*References:*
- [mathoverflow/131973](https://mathoverflow.net/questions/131973), asked by user
  [*Mihir Sheth*](https://mathoverflow.net/users/34414/mihir-sheth).
-/

@[expose] public section

namespace Mathoverflow131973

/-- The prime $17$ divides $\sum_{k=1}^{16} k^k$. -/
@[category test, AMS 11]
theorem seventeen_dvd : 17 ∣ ∑ k ∈ Finset.Ico 1 17, k ^ k := by
  decide +kernel

/-- The prime $19$ divides $\sum_{k=1}^{18} k^k$. -/
@[category test, AMS 11]
theorem nineteen_dvd : 19 ∣ ∑ k ∈ Finset.Ico 1 19, k ^ k := by
  decide +kernel

/-- Are $17$ and $19$ the only primes $p$ dividing $\sum_{k=1}^{p-1} k^k$? -/
@[category research open, question, AMS 11]
theorem mathoverflow_131973 :
    ∀ p : ℕ, p.Prime →
      (p ∣ (∑ k ∈ Finset.Ico 1 p, k ^ k) ↔ p = 17 ∨ p = 19) := by
  sorry

end Mathoverflow131973
