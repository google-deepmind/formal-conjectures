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
# Mathoverflow 80550: Injectivity of ratios of binomial coefficients

For an integer $n \geq 2$, consider
$$f_n(a, b) = \left(\frac{\binom{n}{a}}{\binom{n}{b}}\right)^{1/(b-a)}$$
on pairs of integers $0 \leq a < b \leq n$ with $a + b \neq n$. The condition $a + b \neq n$
excludes the pairs on which $\binom{n}{a} = \binom{n}{b}$, where $f_n$ equals $1$.

Is $f_n$ injective on this domain? The question was checked by computer for $n \leq 675$.
It arose in a study of self-intersections of Bézier curves, attributed to William Wu.

*References:*
- [mathoverflow/80550](https://mathoverflow.net/questions/80550).
-/

@[expose] public section

namespace Mathoverflow80550

/--
$f_n(a, b) = \left(\binom{n}{a} / \binom{n}{b}\right)^{1/(b-a)}$.
-/
noncomputable def binomRatioRoot (n a b : ℕ) : ℝ :=
  ((n.choose a : ℝ) / (n.choose b : ℝ)) ^ ((1 : ℝ) / ((b : ℝ) - (a : ℝ)))

/--
For integers $n \geq 2$, is
$f_n(a, b) = \left(\binom{n}{a}/\binom{n}{b}\right)^{1/(b-a)}$
injective on pairs of integers $0 \leq a < b \leq n$ with $a + b \neq n$?
-/
@[category research open, question, AMS 5]
theorem mathoverflow_80550 :
    ∀ n : ℕ, 2 ≤ n →
      ∀ a b c d : ℕ,
        a < b → b ≤ n → a + b ≠ n →
        c < d → d ≤ n → c + d ≠ n →
        binomRatioRoot n a b = binomRatioRoot n c d →
        a = c ∧ b = d := by
  sorry

end Mathoverflow80550
