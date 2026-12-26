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
# Problem 14.68

by M. V. Neshchadim

*References:*
- [The Kourovka Notebook](https://arxiv.org/abs/1401.0300v52), Problem 14.68.
-/

@[expose] public section

namespace Kourovka.«14.68»

open MvPolynomial

/-- An automorphism of $\mathbb{C}[x_1, \ldots, x_n]$ is *linear* if it sends each variable to a
homogeneous linear polynomial. -/
def IsLinearAutomorphism {n : ℕ}
    (F : MvPolynomial (Fin n) ℂ ≃ₐ[ℂ] MvPolynomial (Fin n) ℂ) : Prop :=
  ∀ i : Fin n, ∃ c : Fin n → ℂ, F (X i) = ∑ j : Fin n, C (c j) * X j

/--
(Well-known problem.) Suppose that $F$ is an automorphism of order $2$ of the polynomial ring
$R_n = \mathbb{C}[x_1, \ldots, x_n]$, $n > 2$. Does there exist an automorphism $G$ of $R_n$ such
that $G^{-1} F G$ is a linear automorphism?
-/
@[category research open, question, AMS 14 20]
theorem kourovka_14_68 :
    ∀ n : ℕ, 2 < n →
      ∀ F : MvPolynomial (Fin n) ℂ ≃ₐ[ℂ] MvPolynomial (Fin n) ℂ, orderOf F = 2 →
        ∃ G : MvPolynomial (Fin n) ℂ ≃ₐ[ℂ] MvPolynomial (Fin n) ℂ,
          IsLinearAutomorphism (G⁻¹ * F * G) := by
  sorry

/-- The identity automorphism is linear. -/
@[category test, AMS 14 20]
theorem isLinearAutomorphism_one (n : ℕ) :
    IsLinearAutomorphism (1 : MvPolynomial (Fin n) ℂ ≃ₐ[ℂ] MvPolynomial (Fin n) ℂ) := by
  intro i
  refine ⟨fun j => if j = i then 1 else 0, ?_⟩
  simp [apply_ite]

end Kourovka.«14.68»
