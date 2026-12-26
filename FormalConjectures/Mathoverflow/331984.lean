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
# Mathoverflow 331984: Bounded positive integers divisible by a shifted totient

Let $\varphi$ be Euler's totient function. Zhi-Wei Sun asked whether for every integer $m>1$
there is a positive integer $n\le m^2-m$ such that $\varphi(m+n)$ divides $n$.

*References:*
- [mathoverflow/331984](https://mathoverflow.net/questions/331984).
- Asked by [*Zhi-Wei Sun*](https://mathoverflow.net/users/124654/zhi-wei-sun).
- [OEIS A248568](https://oeis.org/A248568).
-/

@[expose] public section

namespace Mathoverflow331984

/-- Is it true that for every integer $m>1$ there exists a positive integer $n\le m^2-m$
such that $\varphi(m+n)$ divides $n$? -/
@[category research open, question, AMS 11]
theorem mathoverflow_331984 :
    ∀ m : ℕ, 1 < m → ∃ n : ℕ,
      0 < n ∧ n ≤ m ^ 2 - m ∧ Nat.totient (m + n) ∣ n := by
  sorry

end Mathoverflow331984
