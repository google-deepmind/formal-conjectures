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
# OEIS A220420

The power product expansion of the partition generating function is
$\sum_{n \geq 0} p(n) x^n = \prod_{k \geq 1} (1 + a(k) x^k)$.
Alkauskas conjectured that for every $k \geq 1$, the coefficients
$a(8k+2)$, $a(8k+4)$ and $a(8k+6)$ are negative, while $a(8k)$ is positive.

*References:*
- [OEIS A220420](https://oeis.org/A220420)
-/

@[expose] public section

namespace OeisA220420

/-- The partition function $p(n)$, as an integer. -/
def p (n : ℕ) : ℤ := Nat.partitionNumber n

/-- Auxiliary array from the OEIS recurrence for the power-product coefficients.
$A(1,n) = p(n)$, $A(m,n) = 0$ when $m > n$, and
$A(m,n) = A(m-1,n) - A(m-1,m-1) \cdot A(m, n-m+1)$ for $n \geq m \geq 2$. -/
def A : ℕ → ℕ → ℤ
  | 0, _ => 0
  | 1, n => p n
  | m + 2, n =>
      if n < m + 2 then 0
      else A (m + 1) n - A (m + 1) (m + 1) * A (m + 2) (n - (m + 2) + 1)
termination_by m n => (m, n)
decreasing_by
  · exact Prod.Lex.left _ _ (by omega)
  · exact Prod.Lex.left _ _ (by omega)
  · apply Prod.Lex.right
    omega

/-- The power-product coefficient $a(n) = A(n,n)$. -/
def a (n : ℕ) : ℤ := A n n

/-- Alkauskas's sign conjecture: for every $k \geq 1$, $a(8k+2)$, $a(8k+4)$ and
$a(8k+6)$ are negative, and $a(8k)$ is positive. -/
@[category research open, AMS 5 11]
theorem alkauskas_sign_conjecture :
    ∀ k : ℕ, 1 ≤ k →
      a (8 * k + 2) < 0 ∧ a (8 * k + 4) < 0 ∧ a (8 * k + 6) < 0 ∧ 0 < a (8 * k) := by
  sorry

end OeisA220420
