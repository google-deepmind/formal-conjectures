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
# Mathoverflow 496222: p-adic valuations of generalized Franel numbers

Let $f_n^{(r)} = \sum_{k=0}^{n} \binom{n}{k}^r$ be the generalized Franel numbers. This file
formalizes two conjectures on the $p$-adic valuations of these numbers.

*References:*
- [mathoverflow/496222](https://mathoverflow.net/questions/496222).
- Asked by [*Fabius Wiesner*](https://mathoverflow.net/users/136218/fabius-wiesner).
-/

@[expose] public section

namespace Mathoverflow496222

/-- The generalized Franel number $f_n^{(r)} = \sum_{k=0}^{n} \binom{n}{k}^r$. -/
def franel (r n : ℕ) : ℕ :=
  ∑ k ∈ Finset.range (n + 1), n.choose k ^ r

/-- Is $\nu_2\bigl(f_{2^q-1}^{(2^m+1)}\bigr) = 3q+m-3$ for all integers $m \ge 1$ and
$q \ge 5$? The asker notes that the lower bound on $q$ might need to depend on $m$. -/
@[category research open, question, AMS 5 11]
theorem mathoverflow_496222 :
    ∀ m q : ℕ, 1 ≤ m → 5 ≤ q →
      padicValNat 2 (franel (2 ^ m + 1) (2 ^ q - 1)) = 3 * q + m - 3 := by
  sorry

/-- For every odd prime $p$ and all integers $m, q \ge 1$,
$\nu_p\bigl(f_{p^q-1}^{(p^m+1)}\bigr) = m+q$. -/
@[category research open, AMS 5 11]
theorem mathoverflow_496222.variants.odd_prime :
    ∀ p : ℕ, p.Prime → 2 < p → ∀ m q : ℕ, 1 ≤ m → 1 ≤ q →
      padicValNat p (franel (p ^ m + 1) (p ^ q - 1)) = m + q := by
  sorry

end Mathoverflow496222
