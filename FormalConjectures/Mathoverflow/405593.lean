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
# Mathoverflow 405593: Are Erdős polynomials irreducible?

Define the Erdős polynomial by
$f_n(x) := \sum_{0 \leq i,j \leq n} x^{ij}$.

Is $f_n(x)$ irreducible over $\mathbb{Q}$ for every $n \geq 1$?

The constant polynomial $f_0(x) = 1$ is a unit, so the question is stated for $n \geq 1$.
The polynomial is irreducible for all $n \leq 20$, and computational checks reported in the
comments extend this to $n \leq 232$.

*References:*
- [mathoverflow/405593](https://mathoverflow.net/questions/405593).
- [OEIS A027424](https://oeis.org/A027424).
-/

@[expose] public section

namespace Mathoverflow405593

/-- The Erdős polynomial $f_n(x) = \sum_{0 \leq i,j \leq n} x^{ij}$. -/
noncomputable def erdosPolynomial (n : ℕ) : Polynomial ℚ :=
  ∑ i ∈ Finset.range (n + 1), ∑ j ∈ Finset.range (n + 1), Polynomial.X ^ (i * j)

/-- Is the Erdős polynomial $f_n$ irreducible over $\mathbb{Q}$ for every $n \geq 1$? -/
@[category research open, question, AMS 11 12]
theorem mathoverflow_405593 :
    ∀ n : ℕ, 1 ≤ n → Irreducible (erdosPolynomial n) := by
  sorry

end Mathoverflow405593
