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
# Positivity of quotients of `q`-binomial coefficients

Gatzweiler and Krattenthaler conjecture that if the quotient of two `q`-binomial coefficients with
the same top argument is a polynomial, then it has non-negative coefficients.

*Reference:* [arxiv/2502.06032](https://arxiv.org/abs/2502.06032)
**A positivity conjecture for a quotient of $q$-binomial coefficients**
by *Mona Gatzweiler, Christian Krattenthaler*
-/

@[expose] public section

namespace Arxiv.«2502.06032»

open Polynomial

/-- The `q`-binomial coefficient `[n choose k]_q` as a polynomial in `q`, defined by the
`q`-Pascal recursion `[n+1 choose k+1]_q = [n choose k]_q + q ^ (k+1) [n choose k+1]_q`. -/
noncomputable def qBinom : ℕ → ℕ → ℤ[X]
  | _, 0 => 1
  | 0, _ + 1 => 0
  | n + 1, k + 1 => qBinom n k + X ^ (k + 1) * qBinom n (k + 1)

/-- Conjecture of Gatzweiler and Krattenthaler: if `[n choose k]_q / [n choose m]_q` is a
polynomial in `q`, then all of its coefficients are non-negative. -/
@[category research open, AMS 5 11]
theorem qBinom_quotient_nonneg (n k m : ℕ) (hm : m ≤ n) (P : ℤ[X])
    (hP : P * qBinom n m = qBinom n k) (i : ℕ) : 0 ≤ P.coeff i := by
  sorry

end Arxiv.«2502.06032»
