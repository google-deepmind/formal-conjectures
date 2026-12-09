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
# Collatz orbits with a new minimum of a product over terms $\equiv 4 \pmod 6$

A391017 lists the starting values $k$ of Collatz ($3x+1$) orbits that achieve a new minimum of
$\prod_{j \equiv 4 \pmod 6} (j-1)/j$, the product over the terms $j$ of the orbit of $k$:
$1, 3, 7, 9, 25, 27, 33, \dots$. The orbit runs from $k$ to the first time it reaches $1$.

A391016 is the decimal expansion $0.515204833419\dots$ of "an observed ratio". Sigg (§2) defines
$\sigma_0$ as the infimum of these orbit products, so a bound by $\sigma_0$ itself would be
automatic; neither the OEIS entries nor the paper give $\sigma_0$ in closed form. The numerical
content of the conjecture is therefore stated with the listed twelve digits: the main statement
says the products never fall below $0.515204833419$, which is weaker than a bound by the exact
constant, and the variant `sInf_orbitProducts_digits` says that the infimum has exactly these
first twelve digits.

*References:*
- [A391017](https://oeis.org/A391017)
- [A391016](https://oeis.org/A391016)
-/

@[expose] public section

namespace OeisA391017

/-- The Collatz map. -/
def collatz (n : ℕ) : ℕ := if n % 2 = 0 then n / 2 else 3 * n + 1

/-- The product of $(j - 1)/j$ over the terms $j \equiv 4 \pmod 6$ among the first $N + 1$
terms of the orbit of `k`. -/
def orbitProduct (k N : ℕ) : ℚ :=
  ∏ i ∈ Finset.range (N + 1),
    if collatz^[i] k % 6 = 4 then ((collatz^[i] k : ℚ) - 1) / (collatz^[i] k) else 1

/-- The twelve listed digits of A391016, as a rational number (a truncation of the constant). -/
def a391016 : ℚ := 515204833419 / 10 ^ 12

/-- The orbit of $3$ is $3, 10, 5, 16, 8, 4, 2, 1$, which gives
$\frac{9}{10} \cdot \frac{15}{16} \cdot \frac{3}{4} = \frac{81}{128}$. -/
@[category test, AMS 11]
theorem orbitProduct_three : orbitProduct 3 7 = 81 / 128 := by
  decide +kernel

@[category test, AMS 11]
theorem collatz_iterate_three : collatz^[7] 3 = 1 := by
  decide

/--
"It is conjectured that A391016 is a lower bound of these products."

Numerical form: the products never fall below the twelve listed digits $0.515204833419$ of
A391016. This is weaker than a bound by the exact (undefined in closed form) constant. The
statement quantifies over the starting values whose orbit reaches $1$, first at step $N$.
-/
@[category research open, AMS 11]
theorem conjecture (k N : ℕ) (hk : 1 ≤ k) (hN : collatz^[N] k = 1)
    (hfirst : ∀ i < N, collatz^[i] k ≠ 1) : a391016 ≤ orbitProduct k N := by
  sorry

/-- The orbit products of the starting values whose orbit reaches $1$, first at step $N$. -/
def orbitProducts : Set ℝ :=
  {x | ∃ k N : ℕ, 1 ≤ k ∧ collatz^[N] k = 1 ∧ (∀ i < N, collatz^[i] k ≠ 1) ∧
    x = (orbitProduct k N : ℝ)}

/--
Stronger form: the infimum $\sigma_0$ of the orbit products (Sigg, §2) begins with the twelve
listed digits of A391016, that is $0.515204833419 \le \sigma_0 < 0.515204833420$.
-/
@[category research open, AMS 11]
theorem sInf_orbitProducts_digits :
    (a391016 : ℝ) ≤ sInf orbitProducts ∧ sInf orbitProducts < (a391016 : ℝ) + 1 / 10 ^ 12 := by
  sorry

end OeisA391017
