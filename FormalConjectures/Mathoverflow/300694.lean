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
# Mathoverflow 300694: Small common primitive roots modulo two distinct primes

Zhi-Wei Sun conjectured that for any two distinct primes $p$ and $q$ there is a positive integer
$g\le\sqrt{4pq+1}$ that is a primitive root modulo both $p$ and $q$.

*References:*
- [mathoverflow/300694](https://mathoverflow.net/questions/300694).
- Asked by [*Zhi-Wei Sun*](https://mathoverflow.net/users/124654/zhi-wei-sun).
- [OEIS A291690](https://oeis.org/A291690).
- [Z.-W. Sun, New observations on primitive roots modulo primes](https://arxiv.org/abs/1405.0290).
-/

@[expose] public section

namespace Mathoverflow300694

/-- Sun's conjecture: for any distinct primes $p$ and $q$, there is a positive integer
$g\le\sqrt{4pq+1}$ that is a primitive root modulo $p$ and modulo $q$. -/
@[category research open, AMS 11]
theorem mathoverflow_300694 :
    ∀ p q : ℕ, p.Prime → q.Prime → p ≠ q → ∃ g : ℕ, 0 < g ∧
      (g : ℝ) ≤ Real.sqrt (4 * (p : ℝ) * (q : ℝ) + 1) ∧
      orderOf (g : ZMod p) = p - 1 ∧ orderOf (g : ZMod q) = q - 1 := by
  sorry

end Mathoverflow300694
