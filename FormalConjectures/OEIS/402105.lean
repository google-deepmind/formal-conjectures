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
# OEIS A402105

$a(n)$ is the least $k$ such that the $k$-th prime is the greatest prime factor of $m(m+1)$ for
some $m \ge 1$ with $A002110(n) \le m(m+1) < A002110(n+1)$, where $A002110(n)$ is the product of
the first $n$ primes.

*References:*
- [OEIS A402105](https://oeis.org/A402105)
- [OEIS A002110](https://oeis.org/A002110)
-/

@[expose] public section

namespace OeisA402105

/-- The product of the first $n$ primes, OEIS A002110. -/
noncomputable def primorialIndex (n : ℕ) : ℕ :=
  ∏ i ∈ Finset.range n, Nat.nth Nat.Prime i

/--
Conjecture: $a(n) > n$ for all $n \ge 30$. Equivalently, for every $n \ge 30$ and every
$m \ge 1$ with $A002110(n) \le m(m+1) < A002110(n+1)$, the greatest prime factor of $m(m+1)$ is
larger than the $n$-th prime.
-/
@[category research open, AMS 11]
theorem gt_index (n : ℕ) (hn : 30 ≤ n) (m : ℕ) (hm : 1 ≤ m)
    (hlo : primorialIndex n ≤ m * (m + 1)) (hhi : m * (m + 1) < primorialIndex (n + 1)) :
    Nat.nth Nat.Prime (n - 1) < (m * (m + 1)).maxPrimeFac := by
  sorry

end OeisA402105
