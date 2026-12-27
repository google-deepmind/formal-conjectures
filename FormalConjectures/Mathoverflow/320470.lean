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
# Mathoverflow 320470: Square values of normalized determinants of Legendre symbols

For an odd prime $p$ and integers $c,d$, let
$[c,d]_p=\det\left[\left(\frac{i^2+cij+dj^2}{p}\right)\right]_{0\le i,j\le p-1}$.
Zhi-Wei Sun conjectured that certain normalizations of these determinants are squares.
This file formalizes his Conjecture 2. His Conjecture 1, and its extension to Jacobi symbols,
was proved by She and Sun and is not included.

*References:*
- [mathoverflow/320470](https://mathoverflow.net/questions/320470).
- Asked by [*Zhi-Wei Sun*](https://mathoverflow.net/users/124654/zhi-wei-sun).
- [She and Sun, Determinants involving binary forms](https://arxiv.org/abs/2407.04642).
-/

@[expose] public section

namespace Mathoverflow320470

/-- The determinant $[c,d]_p$ of the matrix of Legendre symbols
$\left(\frac{i^2+cij+dj^2}{p}\right)$ for $0\le i,j\le p-1$. For prime $p$ the Jacobi symbol
agrees with the Legendre symbol. -/
def D (c d : ℤ) (p : ℕ) : ℤ :=
  Matrix.det (Matrix.of fun i j : Fin p ↦
    jacobiSym ((i : ℤ) ^ 2 + c * (i : ℤ) * (j : ℤ) + d * (j : ℤ) ^ 2) p)

/-- Conjecture 2(i): if $p\equiv 5\pmod 8$ is prime and $p=x^2+y^2$ with $4\mid x-1$, then
$[3,2]_p/((p-1)^2x)$ is a square in $\mathbb Q$. -/
@[category research open, AMS 11]
theorem mathoverflow_320470 :
    ∀ p : ℕ, p.Prime → p % 8 = 5 → ∀ x y : ℤ,
      (p : ℤ) = x ^ 2 + y ^ 2 → 4 ∣ x - 1 →
      IsSquare ((D 3 2 p : ℚ) / (((p : ℚ) - 1) ^ 2 * x)) := by
  sorry

/-- Conjecture 2(ii): if $p\equiv 3\pmod 8$ is prime and $p=x^2+2y^2$ with $4\mid x-1$, then
there is $a\in\mathbb N$ such that
$[4,2]_p=-[8,8]_p=(-1)^{(p-3)/8}2^{p-3}(p-1)^2a^2x$. -/
@[category research open, AMS 11]
theorem mathoverflow_320470.variants.part_ii :
    ∀ p : ℕ, p.Prime → p % 8 = 3 → ∀ x y : ℤ,
      (p : ℤ) = x ^ 2 + 2 * y ^ 2 → 4 ∣ x - 1 →
      ∃ a : ℕ, D 4 2 p = -D 8 8 p ∧
        D 4 2 p = (-1) ^ ((p - 3) / 8) * 2 ^ (p - 3) * ((p : ℤ) - 1) ^ 2 * (a : ℤ) ^ 2 * x := by
  sorry

/-- Conjecture 2(iii): if $p\equiv 7\pmod{12}$ is prime and $p=x^2+3y^2$ with $3\mid x-1$,
then $[3,3]_p/(2^{(p-7)/2}(p-1)^2x)$ is a square in $\mathbb Q$. -/
@[category research open, AMS 11]
theorem mathoverflow_320470.variants.part_iii :
    ∀ p : ℕ, p.Prime → p % 12 = 7 → ∀ x y : ℤ,
      (p : ℤ) = x ^ 2 + 3 * y ^ 2 → 3 ∣ x - 1 →
      IsSquare ((D 3 3 p : ℚ) /
        (2 ^ ((p - 7) / 2) * ((p : ℚ) - 1) ^ 2 * x)) := by
  sorry

/-- Conjecture 2(iv): if $p\equiv 11,15,23\pmod{28}$ is prime and $p=x^2+7y^2$ with
$\left(\frac{x}{7}\right)=1$, then $-[21,112]_p/((p-1)^2x)$ is a square in $\mathbb Q$. -/
@[category research open, AMS 11]
theorem mathoverflow_320470.variants.part_iv :
    ∀ p : ℕ, p.Prime → (p % 28 = 11 ∨ p % 28 = 15 ∨ p % 28 = 23) → ∀ x y : ℤ,
      (p : ℤ) = x ^ 2 + 7 * y ^ 2 → jacobiSym x 7 = 1 →
      IsSquare (-(D 21 112 p : ℚ) / (((p : ℚ) - 1) ^ 2 * x)) := by
  sorry

/-- Conjecture 2(v): if $p$ is an odd prime with $p\equiv 1,2,4\pmod 7$ and $p=x^2+7y^2$ with
$\left(\frac{x}{7}\right)=1$, then $(-1)^{(p-1)/2}[42,-7]_p/(8(p-1)x)$ is a square in
$\mathbb Q$. -/
@[category research open, AMS 11]
theorem mathoverflow_320470.variants.part_v :
    ∀ p : ℕ, p.Prime → p ≠ 2 → (p % 7 = 1 ∨ p % 7 = 2 ∨ p % 7 = 4) → ∀ x y : ℤ,
      (p : ℤ) = x ^ 2 + 7 * y ^ 2 → jacobiSym x 7 = 1 →
      IsSquare ((-1) ^ ((p - 1) / 2) * (D 42 (-7) p : ℚ) /
        (8 * ((p : ℚ) - 1) * x)) := by
  sorry

end Mathoverflow320470
