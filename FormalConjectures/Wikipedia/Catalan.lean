/-
Copyright 2025 The Formal Conjectures Authors.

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
# Catalan's conjecture and related Diophantine equations

*References:*
- [Wikipedia - Catalan's conjecture](https://en.wikipedia.org/wiki/Catalan%27s_conjecture)
- [arXiv:2507.12397](https://arxiv.org/abs/2507.12397) (Lebesgue-Nagell equation)
- Pillai, S. S. (1936). "On the equation $x^a - y^b = c$". Journal of the Indian Mathematical
  Society. 2: 119–122.
-/

@[expose] public section

namespace Catalan

set_option linter.style.formal_proof_palomar false in
/--
The only natural number solution to the equation $x^a - y^b = 1$ such that $a, b > 1$ and
$x, y > 0$ is given by $a = 2$, $b = 3$, $x = 3$, and $y = 2$.
-/
@[category research solved, AMS 11,
  formal_proof using lean4 at "https://github.com/cadamcat/catalan-lean4/blob/4bf1f742eb341decbdfc59ec56e1616f4d13e33b/Catalan/Final/Assembly.lean#L32",
  formal_proof using lean4 at
  "https://palomar-registry.org/entry.html?id=PALOMAR-2026-10-06-000009"]
theorem catalans_conjecture (a b x y : ℕ) (ha : 1 < a) (hb : 1 < b) (hx : 0 < x) (hy : 0 < y)
    (heq : x ^ a - y ^ b = 1) : a = 2 ∧ b = 3 ∧ x = 3 ∧ y = 2 := by
  sorry

/--
For positive integers a, b, and c, there are only finitely many positive solutions (x, y, m, n) to the
equation $ax^n - by^m = c$ where $(m, n) \neq (2, 2)$ and $x, y > 1$.

The conjecture holds: Høystad gave a Lean proof, registered as
[PALOMAR-2026-12-19-000014](https://palomar-registry.org/entry.html?id=PALOMAR-2026-12-19-000014).
-/
@[category research solved, AMS 11, formal_proof using lean4 at
  "https://palomar-registry.org/entry.html?id=PALOMAR-2026-12-19-000014"]
theorem pillais_conjecture (a b c : ℕ) (ha : 0 < a) (hb : 0 < b) (hc : 0 < c) :
    { (x, y, m, n) : (ℕ × ℕ × ℕ × ℕ) |
      1 < x ∧ 1 < y ∧ 1 < m ∧ 1 < n ∧ (m, n) ≠ (2, 2) ∧
      a * x^n - b * y^m = c }.Finite := by
  sorry

/--
The fixed-gap form of Pillai's conjecture: for every positive integer $k$, the equation
$x^a - y^b = k$ has only finitely many solutions in integers $x, a, y, b > 1$.
Both exponents are unrestricted above $1$, including the case of two squares.
See [Wikipedia](https://en.wikipedia.org/wiki/Catalan%27s_conjecture#Pillai's_conjecture).
-/
@[category research open, AMS 11]
theorem pillais_conjecture.variants.fixed_gap :
    ∀ k : ℕ, 0 < k →
      { (x, a, y, b) : (ℕ × ℕ × ℕ × ℕ) |
        1 < x ∧ 1 < a ∧ 1 < y ∧ 1 < b ∧ x ^ a = y ^ b + k }.Finite := by
  sorry

@[category test, AMS 11]
theorem pillais_conjecture.variants.fixed_gap.test_one :
    1 < 3 ∧ 1 < 2 ∧ 1 < 2 ∧ 1 < 3 ∧ (3 : ℕ) ^ 2 = 2 ^ 3 + 1 := by
  norm_num

@[category test, AMS 11]
theorem pillais_conjecture.variants.fixed_gap.test_seven :
    1 < 2 ∧ 1 < 4 ∧ 1 < 3 ∧ 1 < 2 ∧ (2 : ℕ) ^ 4 = 3 ^ 2 + 7 := by
  norm_num

end Catalan

/-  ## Lebesgue-Nagell equation -/

namespace LebesgueNagell

/--
**Lebesgue-Nagell Equation Conjecture**

For any odd prime $p$, the only integer solutions $(x, y)$ to the equation $x^2 - 2 = y^p$
are $(x, y) = (\pm 1, -1)$.

*Reference:* Ethan Katz and Kyle Pratt, "On the Lebesgue-Nagell equation $x^2 - 2 = y^p$",
[arXiv:2507.12397](https://arxiv.org/abs/2507.12397)
-/
@[category research open, AMS 11]
theorem lebesgue_nagell (p : ℕ) (hp : p.Prime) (hodd : Odd p) (x y : ℤ) :
    x ^ 2 - 2 = y ^ p ↔ (x = 1 ∨ x = -1) ∧ y = -1 := by
  sorry

/-- The pair $(1, -1)$ is a solution to $x^2 - 2 = y^p$ for any odd $p$. -/
@[category test, AMS 11]
theorem lebesgue_nagell_solution_pos_one (p : ℕ) (hodd : Odd p) :
    (1 : ℤ) ^ 2 - 2 = (-1 : ℤ) ^ p := by
  simp [hodd.neg_one_pow]

/-- The pair $(-1, -1)$ is a solution to $x^2 - 2 = y^p$ for any odd $p$. -/
@[category test, AMS 11]
theorem lebesgue_nagell_solution_neg_one (p : ℕ) (hodd : Odd p) :
    (-1 : ℤ) ^ 2 - 2 = (-1 : ℤ) ^ p := by
  simp [hodd.neg_one_pow]

end LebesgueNagell
