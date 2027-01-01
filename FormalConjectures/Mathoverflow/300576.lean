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
# Mathoverflow 300576: Primes plus squarefree combinations of powers

Zhi-Wei Sun conjectured that every integer $n>7$ can be written as
$p+2^k+(1+(n\bmod 2))\cdot 5^m$, where $p$ is an odd prime and the second summand is
squarefree. He also asked an analogous question with powers of $3$.

*References:*
- [mathoverflow/300576](https://mathoverflow.net/questions/300576).
- Asked by [*Zhi-Wei Sun*](https://mathoverflow.net/users/124654/zhi-wei-sun).
- [OEIS A304081](https://oeis.org/A304081).
- [OEIS A304034](https://oeis.org/A304034).
-/

@[expose] public section

namespace Mathoverflow300576

/-- Sun's conjecture: every integer $n>7$ can be written as $p+2^k+(1+(n\bmod 2))\cdot 5^m$,
where $p$ is an odd prime, $k,m\ge 0$, and $2^k+(1+(n\bmod 2))\cdot 5^m$ is squarefree. -/
@[category research open, AMS 11]
theorem mathoverflow_300576 :
    ∀ n : ℕ, 7 < n → ∃ p k m : ℕ, p.Prime ∧ Odd p ∧
      Squarefree (2 ^ k + (1 + n % 2) * 5 ^ m) ∧
      n = p + 2 ^ k + (1 + n % 2) * 5 ^ m := by
  sorry

/-- Can every integer $n>11$ be written as $p+2^k+(1+(n\bmod 2))\cdot 3^m$, where $p$ is
a prime, $k,m>0$, and $2^k+(1+(n\bmod 2))\cdot 3^m$ is squarefree? -/
@[category research open, question, AMS 11]
theorem mathoverflow_300576.variants.powers_of_three :
    ∀ n : ℕ, 11 < n → ∃ p k m : ℕ, p.Prime ∧ 0 < k ∧ 0 < m ∧
      Squarefree (2 ^ k + (1 + n % 2) * 3 ^ m) ∧
      n = p + 2 ^ k + (1 + n % 2) * 3 ^ m := by
  sorry

end Mathoverflow300576
