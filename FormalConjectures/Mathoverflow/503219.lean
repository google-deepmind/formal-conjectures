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
# Mathoverflow 503219

Is
$$\frac{1}{2^{1+it}} + \frac{1}{3^{1+it}} + \frac{1}{5^{1+it}} \neq 0$$
for every real number $t$?

The four exponentials conjecture implies an affirmative answer, as shown in an answer to the
source question. This differs from the Erdős–Ingham problem in Erdős Problem 967, which asks about
$1 + 2^{-1-it} + 3^{-1-it} + 5^{-1-it}$ and has an additional leading term.

*References:*
- [mathoverflow/503219](https://mathoverflow.net/questions/503219), asked by user
  [*DesmondMiles*](https://mathoverflow.net/users/143053/desmondmiles).
- [erdosproblems.com/967](https://www.erdosproblems.com/967)
-/

@[expose] public section

namespace Mathoverflow503219

/-- Is $2^{-1-it} + 3^{-1-it} + 5^{-1-it}$ nonzero for every real $t$?

The answer is yes: it follows from the four exponentials conjecture (proved in Lean 4 in
`openai/math@0a7d702b`, independently verified at `https://math.mit.edu/~drew/schanuel/`), with
a verbatim Lean 4 reduction verified in
`https://github.com/Magicalliuning/mathoverflow-503219-lean` (commit `068f913`). -/
@[category research solved, question, AMS 11 30]
theorem mathoverflow_503219 :
    ∀ t : ℝ, 1 / (2 : ℂ) ^ (1 + t * Complex.I : ℂ) +
      1 / (3 : ℂ) ^ (1 + t * Complex.I : ℂ) +
      1 / (5 : ℂ) ^ (1 + t * Complex.I : ℂ) ≠ 0 := by
  sorry

end Mathoverflow503219
