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
# Mathoverflow 431075: Coefficients equal to $k$ in products $\prod (1 + x^{G_i})$

Let $(G_n)_{n \geq 1}$ be a sequence of positive integers tending to infinity whose ordinary
generating function is rational, and let $P_n(x) = \prod_{i=1}^{n} (1 + x^{G_i})$. For a positive
integer $k$, let $\nu_k(n)$ be the number of coefficients of $P_n$ equal to $k$. This file asks
whether $\sum_{n \geq 0} \nu_k(n) x^n$ is always a rational function.

*References:*
- [mathoverflow/431075](https://mathoverflow.net/questions/431075).
- [mathoverflow/430741](https://mathoverflow.net/questions/430741).
-/

@[expose] public section

namespace Mathoverflow431075

open Polynomial PowerSeries

/-- A formal power series over $\mathbb{Q}$ is rational if it is the quotient of two polynomials. -/
def IsRationalSeries (F : ℚ⟦X⟧) : Prop :=
  ∃ p q : ℚ[X], q ≠ 0 ∧ F * (q : ℚ⟦X⟧) = (p : ℚ⟦X⟧)

/-- The polynomial $P_n(x) = \prod_{i=1}^{n} (1 + x^{G_i})$. -/
noncomputable def partialProduct (G : ℕ → ℕ) (n : ℕ) : ℚ[X] :=
  ∏ i ∈ Finset.Icc 1 n, (1 + Polynomial.X ^ G i)

/-- $\nu_k(n)$, the number of coefficients of $P_n$ that are equal to $k$. -/
noncomputable def coeffCount (G : ℕ → ℕ) (k n : ℕ) : ℕ :=
  {m ∈ Finset.range ((partialProduct G n).natDegree + 1) |
    (partialProduct G n).coeff m = k}.card

/-- If $G_n$ is a sequence of positive integers tending to infinity with rational generating
function, is $\sum_n \nu_k(n) x^n$ rational for every positive integer $k$? -/
@[category research open, question, AMS 5 11]
theorem mathoverflow_431075 :
    ∀ G : ℕ → ℕ, (∀ n, 1 ≤ n → 0 < G n) →
      Filter.Tendsto G Filter.atTop Filter.atTop →
      IsRationalSeries (PowerSeries.mk fun n => (G n : ℚ)) →
        ∀ k : ℕ, 0 < k →
          IsRationalSeries (PowerSeries.mk fun n => (coeffCount G k n : ℚ)) := by
  sorry

end Mathoverflow431075
