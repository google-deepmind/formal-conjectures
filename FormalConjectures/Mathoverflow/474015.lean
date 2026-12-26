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
# Mathoverflow 474015: Small cube roots of two modulo completely split primes

Consider the primes $p$ for which $X^3-2$ splits into linear factors over $\mathbb F_p$.
Identify the roots with their representatives in $\{0,\ldots,p-1\}$. The question is whether
it is impossible that the smallest root, divided by $p$, tends to zero along these primes.

*References:*
- [mathoverflow/474015](https://mathoverflow.net/questions/474015).
- Asked by [*Jakub Konieczny*](https://mathoverflow.net/users/14988/jakub-konieczny).
-/

@[expose] public section

namespace Mathoverflow474015

/-- Is there $\varepsilon>0$ such that for infinitely many primes $p$, the polynomial $X^3-2$
splits completely over $\mathbb F_p$ but has no root in
$\{0,1,\ldots,\lfloor\varepsilon p\rfloor\}$? -/
@[category research open, question, AMS 11]
theorem mathoverflow_474015 :
    ∃ ε : ℝ, 0 < ε ∧
      {p : ℕ | p.Prime ∧ (Polynomial.X ^ 3 - 2 : Polynomial (ZMod p)).Splits ∧
        ∀ a : ℕ, a ≤ ⌊ε * p⌋₊ → ¬ (a : ZMod p) ^ 3 = 2}.Infinite := by
  sorry

end Mathoverflow474015
