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
# Mathoverflow 342353: The converse of Morley's congruence

Morley showed that every prime $p>3$ satisfies
$$\binom{p-1}{(p-1)/2}\equiv(-1)^{(p-1)/2}4^{p-1}\pmod{p^3}.$$
Zhi-Wei Sun conjectured the converse: every odd integer $n>1$ satisfying this congruence
is prime.

*References:*
- [mathoverflow/342353](https://mathoverflow.net/questions/342353).
- Asked by [*Zhi-Wei Sun*](https://mathoverflow.net/users/124654/zhi-wei-sun).
-/

@[expose] public section

namespace Mathoverflow342353

/-- Sun's conjecture: every odd integer $n>1$ satisfying
$\binom{n-1}{(n-1)/2}\equiv(-1)^{(n-1)/2}4^{n-1}\pmod{n^3}$ is prime. -/
@[category research open, AMS 11]
theorem mathoverflow_342353 :
    ∀ n : ℕ, 1 < n → Odd n →
      ((n - 1).choose ((n - 1) / 2) : ℤ) ≡
        (-1) ^ ((n - 1) / 2) * 4 ^ (n - 1) [ZMOD (n : ℤ) ^ 3] →
      n.Prime := by
  sorry

end Mathoverflow342353
