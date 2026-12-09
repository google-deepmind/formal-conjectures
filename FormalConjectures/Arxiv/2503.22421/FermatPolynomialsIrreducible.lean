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
# Irreducibility of `x ^ n + (1 - x) ^ n + a ^ n`

For odd `n`, the polynomial `K_{a,n}(x) = x ^ n + (1 - x) ^ n + a ^ n` has a rational root for some
rational `a ∉ {0, -1}` if and only if Fermat's Last Theorem fails for exponent `n`. Karapetyan
conjectures the stronger statement that these polynomials are irreducible over `ℚ`.

The paper states the conjecture without a parity condition on `n`, but it fails for even `n`: for
`n = 4` and `a = 1` one has `K_{1,4}(x) = 2 (x ^ 2 - x + 1) ^ 2`. This file therefore states the
conjecture for odd `n`, the case relevant to Fermat's Last Theorem.

*Reference:* [arxiv/2503.22421](https://arxiv.org/abs/2503.22421)
**On a property of the polynomials $x^n + (1-x)^n + a^n$**
by *Hayk Karapetyan*
-/

@[expose] public section

namespace Arxiv.«2503.22421»

open Polynomial

/-- The polynomial `K_{a,n}(x) = x ^ n + (1 - x) ^ n + a ^ n` over `ℚ`. -/
noncomputable def K (a : ℚ) (n : ℕ) : ℚ[X] := X ^ n + (1 - X) ^ n + C (a ^ n)

/-- For `a = 1` and `n = 4`, the polynomial `K_{a,n}` is twice a square, so the conjecture needs a
restriction on `n`. -/
@[category test, AMS 11 12]
theorem K_one_four : K 1 4 = 2 * (X ^ 2 - X + 1) ^ 2 := by
  simp only [K, one_pow, map_one]
  ring

/-- Conjecture of Karapetyan: for odd `n ≥ 3` and rational `a ∉ {0, -1}`, the polynomial
`x ^ n + (1 - x) ^ n + a ^ n` is irreducible over `ℚ`. -/
@[category research open, AMS 11 12]
theorem irreducible_K (a : ℚ) (ha0 : a ≠ 0) (ha1 : a ≠ -1) (n : ℕ) (hn : Odd n) (hn3 : 3 ≤ n) :
    Irreducible (K a n) := by
  sorry

end Arxiv.«2503.22421»
