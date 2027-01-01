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
# Mathoverflow 332255: Primes whose modular inverses are squares

For a prime $p$ and $1\le k<p$, let $\overline{k}$ be the unique element of
$\{1,\ldots,p-1\}$ with $k\overline{k}\equiv 1\pmod p$. Zhi-Wei Sun conjectured that for
every prime $p>5$, some prime $q<p$ has an inverse $\overline{q}$ that is an integer square.
For example, the inverse of $13$ modulo $23$ is $4^2$.

*References:*
- [mathoverflow/332255](https://mathoverflow.net/questions/332255).
- Asked by [*Zhi-Wei Sun*](https://mathoverflow.net/users/124654/zhi-wei-sun).
- [OEIS A242425](https://oeis.org/A242425).
- [OEIS A242441](https://oeis.org/A242441).
-/

@[expose] public section

namespace Mathoverflow332255

/-- For every prime $p>5$, there is a prime $q<p$ whose least positive inverse modulo $p$
is an integer square. -/
@[category research open, AMS 11]
theorem mathoverflow_332255 :
    ∀ p : ℕ, p.Prime → 5 < p → ∃ q k : ℕ, q.Prime ∧ q < p ∧
      1 ≤ k ^ 2 ∧ k ^ 2 < p ∧ q * k ^ 2 ≡ 1 [MOD p] := by
  sorry

end Mathoverflow332255
