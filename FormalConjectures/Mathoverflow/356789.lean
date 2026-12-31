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
# Mathoverflow 356789: Squares of primes as $x^2+2y^2+3\cdot 2^z$

Zhi-Wei Sun asked whether for every prime $p$ one can write $p^2=x^2+2y^2+3\cdot 2^z$
with nonnegative integers $x,y,z$. The analogous statement for all integers $n>1$ in place
of $p$ fails for the composite number $5884015571$.

*References:*
- [mathoverflow/356789](https://mathoverflow.net/questions/356789).
- Asked by [*Zhi-Wei Sun*](https://mathoverflow.net/users/124654/zhi-wei-sun).
- [OEIS A301471](https://oeis.org/A301471).
- [OEIS A301472](https://oeis.org/A301472).
-/

@[expose] public section

namespace Mathoverflow356789

/-- For every prime $p$, are there nonnegative integers $x,y,z$ such that
$p^2=x^2+2y^2+3\cdot 2^z$? -/
@[category research open, question, AMS 11]
theorem mathoverflow_356789 :
    ∀ p : ℕ, p.Prime → ∃ x y z : ℕ, p ^ 2 = x ^ 2 + 2 * y ^ 2 + 3 * 2 ^ z := by
  sorry

/-- The example $31^2=29^2+2\cdot 6^2+3\cdot 2^4$ from the source. -/
@[category test, AMS 11]
theorem mathoverflow_356789.test_thirty_one :
    (31 : ℕ) ^ 2 = 29 ^ 2 + 2 * 6 ^ 2 + 3 * 2 ^ 4 := by
  norm_num

end Mathoverflow356789
