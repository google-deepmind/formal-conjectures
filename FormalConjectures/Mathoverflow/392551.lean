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
# Mathoverflow 392551: Products of powers plus or minus one equal to a square plus one

Zhi-Wei Sun conjectured that for every integer $n>2$ the equation
$$(x^n+1)(y^n+1)=z^2+1$$
has no positive integer solutions $x,y,z$, and that for every integer $n>1$ the equation
$$(x^n-1)(y^n-1)=z^2+1$$
has no positive integer solutions $x,y,z$. Sun checked several small values of $n$ for
$x,y\le 3000$. In a comment, Sun further conjectured that $(x^n+1)(y^n+1)=z^n+1$ has no positive
integer solutions for $n\ge 3$.

*References:*
- [mathoverflow/392551](https://mathoverflow.net/questions/392551).
- Asked by [*Zhi-Wei Sun*](https://mathoverflow.net/users/124654/zhi-wei-sun).
-/

@[expose] public section

namespace Mathoverflow392551

/-- For every $n>2$, there are no positive integers $x,y,z$ with $(x^n+1)(y^n+1)=z^2+1$. -/
@[category research open, AMS 11]
theorem mathoverflow_392551 :
    ∀ n : ℕ, 2 < n → ∀ x y z : ℕ, 0 < x → 0 < y → 0 < z →
      (x ^ n + 1) * (y ^ n + 1) ≠ z ^ 2 + 1 := by
  sorry

/-- For every $n>1$, there are no positive integers $x,y,z$ with $(x^n-1)(y^n-1)=z^2+1$.
This has a short elementary proof. If $x$ and $y$ are both odd, then $x^n-1$ and $y^n-1$ are
both even, so $4\mid(x^n-1)(y^n-1)=z^2+1$, which is impossible modulo $4$. If say $x$ is even,
then $4\mid x^n$, so $x^n-1\equiv 3\pmod 4$ and some prime $p\equiv 3\pmod 4$ divides
$x^n-1$, hence divides $z^2+1$, which is impossible since $-1$ is not a square modulo $p$. -/
@[category textbook, AMS 11]
theorem mathoverflow_392551.variants.minus :
    ∀ n : ℕ, 1 < n → ∀ x y z : ℕ, 0 < x → 0 < y → 0 < z →
      ((x : ℤ) ^ n - 1) * ((y : ℤ) ^ n - 1) ≠ (z : ℤ) ^ 2 + 1 := by
  sorry

/-- For every $n>2$, there are no positive integers $x,y,z$ with $(x^n+1)(y^n+1)=z^n+1$. -/
@[category research open, AMS 11]
theorem mathoverflow_392551.variants.same_exponent :
    ∀ n : ℕ, 2 < n → ∀ x y z : ℕ, 0 < x → 0 < y → 0 < z →
      (x ^ n + 1) * (y ^ n + 1) ≠ z ^ n + 1 := by
  sorry

end Mathoverflow392551
