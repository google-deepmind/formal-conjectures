/-
Copyright 2025 The Formal Conjectures Authors.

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
# Erdős Problem 1073

*Reference:* [erdosproblems.com/1073](https://www.erdosproblems.com/1073)
-/

@[expose] public section

open Nat Filter

namespace Erdos1073

/--
Let $A(x)$ count the number of composite $u < x$ such that $n!+1 \equiv 0 (\mod u)$ for some $n$.
-/
noncomputable def A (x : ℕ) : ℝ := {u | u.Composite ∧ ∃ n, n ! + 1 ≡ 0 [MOD u] ∧ u < x}.ncard

/-- Is it true that $A(x) \le x^{o(1)}$? -/
@[category research open, question, AMS 11]
theorem erdos_1073 :
    ∃ (o : ℕ → ℝ), o =o[atTop] (1 : ℕ → ℝ) ∧ ∀ x, A x ≤ x ^ (o x) := by
  sorry

set_option linter.style.formal_proof_palomar false in
/--
An unconditional upper bound of the form $A(x) \ll x / \log x$. This is far from the
conjectured $x^{o(1)}$, but it improves the bound $O(x / \sqrt{\log x \log\log x})$ from
Jain's preprint [aixiv.online/abs/2612.04324](https://aixiv.online/abs/2612.04324).
-/
@[category research solved, AMS 11,
  formal_proof using lean4 at "https://github.com/nulltakt/papers/blob/13956b84bc48764f120dd39446f49937e7371d37/erdos-1073/FactorialDivisors.lean#L505"]
theorem erdos_1073.variants.upper_x_div_log :
    ∃ C : ℝ, 0 < C ∧ ∀ᶠ x : ℕ in atTop, A x ≤ C * x / Real.log x := by
  sorry

end Erdos1073
