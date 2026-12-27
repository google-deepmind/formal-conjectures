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
# Mathoverflow 501926: Decidability of quadratic equations over the Gaussian integers

Siegel proved that there is an algorithm deciding whether a quadratic polynomial equation with
integer coefficients has an integer solution. Zhi-Wei Sun asked whether the same holds for
solutions in the Gaussian integers $\mathbb Z[i]$. The number of variables is part of the input,
so the question asks for a single algorithm that works for every number of variables.

*References:*
- [mathoverflow/501926](https://mathoverflow.net/questions/501926).
- Asked by [*Zhi-Wei Sun*](https://mathoverflow.net/users/124654/zhi-wei-sun).
-/

@[expose] public section

namespace Mathoverflow501926

/-- A finite description of a polynomial: the number $n$ of variables and a list of terms.
Each term consists of an integer coefficient and a list of variable indices; its monomial is
the product of the listed variables. -/
abbrev Input := ℕ × List (ℤ × List ℕ)

/-- Every variable index occurring in the input is less than its number of variables. -/
def Valid (input : Input) : Prop :=
  ∀ t ∈ input.2, ∀ j ∈ t.2, j < input.1

/-- The polynomial with integer coefficients described by an input. -/
noncomputable def polynomial (input : Input) : MvPolynomial (Fin input.1) ℤ :=
  (input.2.map fun t =>
    MvPolynomial.C t.1 *
      (t.2.map fun j =>
        if h : j < input.1 then (MvPolynomial.X ⟨j, h⟩ : MvPolynomial (Fin input.1) ℤ)
        else 0).prod).sum

/-- Is there an algorithm which, given any polynomial $P\in\mathbb Z[z_1,\ldots,z_n]$ of
total degree two, decides whether $P(z_1,\ldots,z_n)=0$ has a solution over
$\mathbb Z[i]$? -/
@[category research open, question, AMS 3 11 68]
theorem mathoverflow_501926 :
    ∃ f : Input → Bool, Computable f ∧
      ∀ input : Input, Valid input → (polynomial input).totalDegree = 2 →
        (f input = true ↔
          ∃ z : Fin input.1 → GaussianInt,
            MvPolynomial.eval₂ (Int.castRingHom GaussianInt) z (polynomial input) = 0) := by
  sorry

end Mathoverflow501926
