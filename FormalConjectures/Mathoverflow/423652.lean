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
# Mathoverflow 423652: Two product congruences for primes congruent to one modulo eight

Zhi-Wei Sun posed two conjectures for primes $p\equiv 1\pmod 8$. For integers $a,b,c$, let
$T_p(a,b,c)$ be the product of $ai^2+bij+cj^2$ over all $1\le i,j\le(p-1)/2$ for which
$p$ does not divide this value.

The first conjecture states that $T_p(1,6,1)\equiv T_p(1,-6,1)\equiv -2^{(p-1)/4}\pmod p$.
The second states that if $p=x^2+2y^2$ with $x,y\in\mathbb Z$ and $x\equiv 1\pmod 4$, then
$T_p(1,4,2)\equiv T_p(1,-4,2)\equiv (-1)^{(x+3)/4}2^{(p-1)/4}\pmod p$.

*References:*
- [mathoverflow/423652](https://mathoverflow.net/questions/423652).
- Asked by [*Zhi-Wei Sun*](https://mathoverflow.net/users/124654/zhi-wei-sun).
-/

@[expose] public section

namespace Mathoverflow423652

/-- The product of $ai^2+bij+cj^2$ over $1\le i,j\le(p-1)/2$ excluding the values
divisible by $p$. -/
def product (p : ℕ) (a b c : ℤ) : ℤ :=
  ∏ ij ∈ ((Finset.Icc 1 ((p - 1) / 2)) ×ˢ (Finset.Icc 1 ((p - 1) / 2))).filter
      (fun ij : ℕ × ℕ =>
        ¬ (p : ℤ) ∣ a * (ij.1 : ℤ) ^ 2 + b * ij.1 * ij.2 + c * (ij.2 : ℤ) ^ 2),
    (a * (ij.1 : ℤ) ^ 2 + b * ij.1 * ij.2 + c * (ij.2 : ℤ) ^ 2)

/-- Sun's conjecture: for every prime $p\equiv 1\pmod 8$, both products for
$i^2\pm 6ij+j^2$ are congruent to $-2^{(p-1)/4}$ modulo $p$. -/
@[category research open, AMS 11]
theorem mathoverflow_423652 :
    ∀ p : ℕ, p.Prime → p % 8 = 1 →
      Int.ModEq p (product p 1 6 1) (-(2 ^ ((p - 1) / 4))) ∧
      Int.ModEq p (product p 1 (-6) 1) (-(2 ^ ((p - 1) / 4))) := by
  sorry

/-- Sun's second conjecture: for every prime $p=x^2+2y^2$ with $p\equiv 1\pmod 8$ and
$x\equiv 1\pmod 4$, both products for $i^2\pm 4ij+2j^2$ are congruent to
$(-1)^{(x+3)/4}2^{(p-1)/4}$ modulo $p$. -/
@[category research open, AMS 11]
theorem mathoverflow_423652.variants.second :
    ∀ p : ℕ, p.Prime → p % 8 = 1 →
      ∀ x y : ℤ, (p : ℤ) = x ^ 2 + 2 * y ^ 2 → Int.ModEq 4 x 1 →
        let rhs : ℤ := (-1) ^ ((x + 3) / 4).natAbs * 2 ^ ((p - 1) / 4)
        Int.ModEq p (product p 1 4 2) rhs ∧ Int.ModEq p (product p 1 (-4) 2) rhs := by
  sorry

end Mathoverflow423652
