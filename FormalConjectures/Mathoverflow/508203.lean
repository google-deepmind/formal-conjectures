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
# Mathoverflow 508203: Positivity of some $q$-series

Define
$$A_m(q) = \frac{(1-q^2)(1-q^4)\cdots(1-q^{2m-2})}{(1-q)(1-q^3)\cdots(1-q^{2m-1})}, \qquad
B_m(q) = \frac{(1-q^4)(1-q^6)\cdots(1-q^{2m})}{(1-q)(1-q^3)\cdots(1-q^{2m+1})}.$$
Write $f(q) \geq 0$ if the Taylor series of $f$ at $q = 0$ has nonnegative coefficients.

Suppose $m \geq 2$ and $A_{m+1}(q) + q B_{m+1}(q) \geq 0$. Is it true that
$$A_m(q)\frac{1-q^{2n}}{1-q^{2n+1}} + q B_m(q)\frac{1-q^{2n+2}}{1-q^{2n+3}} \geq 0$$
for all $n \geq m$? The case $n = m$ is exactly the hypothesis.

*References:*
- [mathoverflow/508203](https://mathoverflow.net/questions/508203)
-/

@[expose] public section

namespace Mathoverflow508203

open PowerSeries

/-- The series $1 - q^k$. -/
noncomputable def oneSubXPow (k : ℕ) : ℚ⟦X⟧ :=
  1 - X ^ k

/-- The series $1 / (1 - q^k)$, for $k \geq 1$. -/
noncomputable def invOneSubXPow (k : ℕ) : ℚ⟦X⟧ :=
  invOfUnit (oneSubXPow k) 1

/--
$A_m(q) = \prod_{i=1}^{m-1} (1 - q^{2i}) \big/ \prod_{i=1}^{m} (1 - q^{2i-1})$.
-/
noncomputable def A (m : ℕ) : ℚ⟦X⟧ :=
  (∏ i ∈ Finset.Icc 1 (m - 1), oneSubXPow (2 * i)) *
    ∏ i ∈ Finset.Icc 1 m, invOneSubXPow (2 * i - 1)

/--
$B_m(q) = \prod_{i=1}^{m-1} (1 - q^{2i+2}) \big/ \prod_{i=1}^{m+1} (1 - q^{2i-1})$.
-/
noncomputable def B (m : ℕ) : ℚ⟦X⟧ :=
  (∏ i ∈ Finset.Icc 1 (m - 1), oneSubXPow (2 * i + 2)) *
    ∏ i ∈ Finset.Icc 1 (m + 1), invOneSubXPow (2 * i - 1)

/-- A series is nonnegative if all of its coefficients are nonnegative. -/
def NonnegCoeffs (f : ℚ⟦X⟧) : Prop :=
  ∀ k : ℕ, 0 ≤ coeff k f

/--
Suppose $m \geq 2$ and $A_{m+1}(q) + q B_{m+1}(q)$ has nonnegative coefficients. Does
$A_m(q) \frac{1-q^{2n}}{1-q^{2n+1}} + q B_m(q) \frac{1-q^{2n+2}}{1-q^{2n+3}}$ have nonnegative
coefficients for every $n \geq m$?
-/
@[category research open, question, AMS 5 11]
theorem mathoverflow_508203 :
    ∀ m : ℕ, 2 ≤ m → NonnegCoeffs (A (m + 1) + X * B (m + 1)) →
      ∀ n : ℕ, m ≤ n →
        NonnegCoeffs (A m * (oneSubXPow (2 * n) * invOneSubXPow (2 * n + 1)) +
          X * B m * (oneSubXPow (2 * n + 2) * invOneSubXPow (2 * n + 3))) := by
  sorry

end Mathoverflow508203
