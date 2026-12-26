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
public import FormalConjectures.Wikipedia.MaximalPrimeGap

/-!
# Mathoverflow 509519: Isolation of consecutive maximal prime gaps

Let $p_0=2,p_1=3,\ldots$ be the primes and $g_n=p_{n+1}-p_n$. The gap $g_n$ is a record
(maximal) gap if it is strictly larger than every earlier gap. The gaps starting at $p=2$ and
$p=3$ are consecutive record gaps. Among the known maximal prime gaps, no other pair of
consecutive record gaps has been found.

*References:*
- [mathoverflow/509519](https://mathoverflow.net/questions/509519).
- Asked by [*Đào Thanh Oai*](https://mathoverflow.net/users/122662/%c4%90%c3%a0o-thanh-oai).
- [OEIS A002386](https://oeis.org/A002386).
-/

@[expose] public section

namespace Mathoverflow509519

/-- Is it true that for every prime $p_n>3$, the gaps starting at $p_n$ and at the next prime
$p_{n+1}$ are not both record gaps? -/
@[category research open, question, AMS 11]
theorem mathoverflow_509519 :
    ∀ n : ℕ, 3 < Nat.nth Nat.Prime n →
      ¬ (MaximalPrimeGap.IsMaximalPrimeGapIndex n ∧
        MaximalPrimeGap.IsMaximalPrimeGapIndex (n + 1)) := by
  sorry

end Mathoverflow509519
