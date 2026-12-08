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

A391016 is the decimal expansion $0.515204833419\dots$ of an observed ratio. The source gives no
closed form, so we use the listed digits.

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

/-- The listed digits of A391016. -/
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

The statement quantifies over the starting values whose orbit reaches $1$, first at step $N$.
-/
@[category research open, AMS 11]
theorem conjecture (k N : ℕ) (hk : 1 ≤ k) (hN : collatz^[N] k = 1)
    (hfirst : ∀ i < N, collatz^[i] k ≠ 1) : a391016 ≤ orbitProduct k N := by
  sorry

end OeisA391017
