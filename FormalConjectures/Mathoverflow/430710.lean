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
# Coefficientwise comparison of quotients of Gaussian polynomials

*References:*
- [T. Amdeberhan, MathOverflow 430710](https://mathoverflow.net/questions/430710)
-/

@[expose] public section

namespace Mathoverflow430710

open Polynomial

/--
Let $P,Q,R,S$ be Gaussian binomial polynomials, each with bottom index
between zero and the top index. Suppose $P\ge Q$ and $R\ge S$ coefficientwise,
$PR$ and $QS$ have equal degree, and both $U=P/S$ and $V=Q/R$ are polynomials.
Must $U-V=(PR-QS)/(RS)$ have only nonnegative coefficients?
-/
@[category research open, question, AMS 5]
theorem quotient_difference :
    ∀ A B a b D E d e : ℕ, B ≤ A → b ≤ a → E ≤ D → e ≤ d →
      let fac := fun n : ℕ ↦ ∏ i ∈ Finset.Icc 1 n, ∑ j ∈ Finset.range i, (X : ℚ[X]) ^ j
      let gaussian := fun n k : ℕ ↦ fac n / (fac k * fac (n - k))
      let P := gaussian A B
      let Q := gaussian a b
      let R := gaussian D E
      let S := gaussian d e
      (∀ i, Q.coeff i ≤ P.coeff i) → (∀ i, S.coeff i ≤ R.coeff i) →
      (P * R).natDegree = (Q * S).natDegree →
      ∀ U V : ℚ[X], P = S * U → Q = R * V → ∀ i, V.coeff i ≤ U.coeff i := by
  sorry

end Mathoverflow430710
