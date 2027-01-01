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
# Mathoverflow 414791: Representations as $w^4+x^4+y^2+z^2$ over a number field

Siegel proved that every totally nonnegative element of a number field is a sum of four squares
in that field. Zhi-Wei Sun asked whether two of these squares can be taken to be fourth powers.
The source writes the nonnegativity condition using $\operatorname{Gal}(K/\mathbb{Q})$; as
noted in the comments, Siegel's theorem concerns elements that are nonnegative under every
real embedding, which is the condition used here.

*References:*
- [mathoverflow/414791](https://mathoverflow.net/questions/414791).
- Asked by [*Zhi-Wei Sun*](https://mathoverflow.net/users/124654/zhi-wei-sun).
- [OEIS A350860](https://oeis.org/A350860).
- Zhi-Wei Sun, *Sums of four rational squares with certain restrictions*,
  [arXiv:2010.05775](https://arxiv.org/abs/2010.05775).
-/

@[expose] public section

namespace Mathoverflow414791

/-- Is every totally nonnegative element of every number field $K$ of the form
$w^4+x^4+y^2+z^2$ with $w,x,y,z\in K$? -/
@[category research open, question, AMS 11]
theorem mathoverflow_414791 :
    ∀ (K : Type) [Field K] [NumberField K] (a : K),
      (∀ σ : K →+* ℝ, 0 ≤ σ a) →
        ∃ w x y z : K, a = w ^ 4 + x ^ 4 + y ^ 2 + z ^ 2 := by
  sorry

/-- Can every natural number $n$ be written as $w^4+\frac{x^4+y^2+z^2}{3^4}$ with
natural numbers $w,x,y,z$? -/
@[category research open, question, AMS 11]
theorem mathoverflow_414791.variants.natural :
    ∀ n : ℕ, ∃ w x y z : ℕ,
      (n : ℚ) = (w : ℚ) ^ 4 + ((x : ℚ) ^ 4 + (y : ℚ) ^ 2 + (z : ℚ) ^ 2) / 3 ^ 4 := by
  sorry

/-- Is every nonnegative rational number of the form $w^4+x^4+y^2+z^2$ with rational
$w,x,y,z$? -/
@[category research open, question, AMS 11]
theorem mathoverflow_414791.variants.rational :
    ∀ a : ℚ, 0 ≤ a → ∃ w x y z : ℚ, a = w ^ 4 + x ^ 4 + y ^ 2 + z ^ 2 := by
  sorry

end Mathoverflow414791
