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
# Mathoverflow 515697: Complex polynomials dividing their convolution squares

For a complex polynomial $A$, let $H_A(x)=\int_0^x A(t)A(x-t)\,dt$. Every nonzero monomial $cx^d$
divides $H_A$. The question asks whether these are the only such polynomials. The source establishes
the statement when $2d+1$ is a prime power and, by computation, for all degrees $d\le 572$.

*References:*
- [mathoverflow/515697](https://mathoverflow.net/questions/515697).
- Asked by [*user679205*](https://mathoverflow.net/users/600502/user679205).
-/

@[expose] public section

namespace Mathoverflow515697

open Polynomial

/-- The convolution square $H_A(x)=\int_0^x A(t)A(x-t)\,dt$ of a complex polynomial,
written using the coefficient formula
$\sum_{i,j}\frac{i!\,j!}{(i+j+1)!}\,a_i a_j x^{i+j+1}$. -/
noncomputable def convolutionSquare (A : ℂ[X]) : ℂ[X] :=
  ∑ i ∈ Finset.range (A.natDegree + 1), ∑ j ∈ Finset.range (A.natDegree + 1),
    C ((i.factorial : ℂ) * (j.factorial : ℂ) / ((i + j + 1).factorial : ℂ) *
      A.coeff i * A.coeff j) * X ^ (i + j + 1)

/-- If a nonzero complex polynomial $A$ divides its convolution square in $\mathbb{C}[x]$,
must $A$ be a monomial $cx^d$? -/
@[category research open, question, AMS 11 12]
theorem mathoverflow_515697 :
    ∀ A : ℂ[X], A ≠ 0 → A ∣ convolutionSquare A →
      ∃ (c : ℂ) (d : ℕ), A = C c * X ^ d := by
  sorry

end Mathoverflow515697
