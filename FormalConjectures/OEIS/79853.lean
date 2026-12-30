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
# OEIS A079853

The sequence A079853 consists of primes $p$ such that $(p-2)! \equiv 1 \pmod{p^2}$. These are
generalized Wilson primes of order 2. Zhi-Wei Sun conjectures that for $n > 1$, every term
$a(n) \equiv 3 \pmod 8$.

*References:*
- [OEIS A079853](https://oeis.org/a079853)
-/

@[expose] public section

namespace OeisA079853

/-- 
For any prime $p > 2$, if $p$ satisfies the generalized Wilson congruence
$(p-2)! \equiv 1 \pmod{p^2}$, then $p \equiv 3 \pmod 8$.
-/
@[category research open, AMS 11]
theorem sun_generalized_wilson_mod_eight :
    ∀ p : ℕ, p.Prime → 2 < p → (Nat.factorial (p - 2)) % (p ^ 2) = 1 % (p ^ 2) →
    p % 8 = 3 := by
  sorry

end OeisA079853
