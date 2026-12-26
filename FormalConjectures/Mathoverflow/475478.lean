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
# Mathoverflow 475478: Monomial positivity for bivariate dual Jacobi-Trudi matrices

Alan Sokal conjectured that replacing each elementary symmetric function $e_k$ in the dual
Jacobi-Trudi matrix for a Schur function $s_\lambda$ by $e_k(x)e_k(y)$ gives a determinant that
is nonnegative in the basis $m_\lambda(x)m_\mu(y)$. Richard Stanley proposed the stronger
conjecture that the homomorphism $f$ defined by $f(e_k(z))=e_k(x)e_k(y)$ sends every monomial
symmetric function to a monomial-positive function.

We use finite sets of variables: for a fixed degree, taking sufficiently many variables gives
the same coefficients as in the ring of symmetric functions. A separately symmetric polynomial
is monomial-positive if and only if all of its monomial coefficients are nonnegative.

*References:*
- [mathoverflow/475478](https://mathoverflow.net/questions/475478).
- Asked by [*Richard Stanley*](https://mathoverflow.net/users/2807/richard-stanley).
- [AKOS25] R. Angarone, J. S. Kim, J. Oh and D. Soskin, *Hadamard products of dual
  Jacobi-Trudi matrices*, [arXiv:2511.08969](https://arxiv.org/abs/2511.08969).
-/

@[expose] public section

namespace Mathoverflow475478

open MvPolynomial

/-- The product $e_k(x)e_k(y)$ in two disjoint sets of $N$ variables, with the convention that
it is zero when $k<0$. -/
noncomputable def elementaryProduct (N : ℕ) (k : ℤ) : MvPolynomial (Fin N ⊕ Fin N) ℚ :=
  if k < 0 then 0 else
    rename Sum.inl (esymm (Fin N) ℚ k.toNat) * rename Sum.inr (esymm (Fin N) ℚ k.toNat)

/-- The determinant of the dual Jacobi-Trudi matrix of $\lambda$, with $e_k$ replaced by
$e_k(x)e_k(y)$. The matrix has size $\lambda_1$ and entries indexed by the conjugate partition. -/
noncomputable def dualJacobiTrudi (N : ℕ) (μ : YoungDiagram) :
    MvPolynomial (Fin N ⊕ Fin N) ℚ :=
  Matrix.det (Matrix.of fun i j : Fin (μ.rowLen 0) =>
    elementaryProduct N ((μ.colLen i : ℤ) - (i : ℕ) + (j : ℕ)))

/-- Sokal's conjecture: for every partition $\lambda$, the dual Jacobi-Trudi determinant with
$e_k$ replaced by $e_k(x)e_k(y)$ has nonnegative coefficients. -/
@[category research open, AMS 5]
theorem mathoverflow_475478 :
    ∀ (μ : YoungDiagram) (N : ℕ) (d : (Fin N ⊕ Fin N) →₀ ℕ),
      0 ≤ (dualJacobiTrudi N μ).coeff d := by
  sorry

/-- Stanley's stronger conjecture: the homomorphism sending $e_k(z)$ to $e_k(x)e_k(y)$ maps
every monomial symmetric function to a monomial-positive function. The polynomial $P$ expresses
$m_\mu$ in the elementary symmetric functions $e_1,\ldots,e_{n+1}$, which are algebraically
independent in $n+1$ variables. -/
@[category research open, AMS 5]
theorem mathoverflow_475478.variants.monomial :
    ∀ (n : ℕ) (μ : n.Partition),
      ∃ P : MvPolynomial (Fin (n + 1)) ℚ,
        aeval (fun k : Fin (n + 1) => esymm (Fin (n + 1)) ℚ (k.val + 1)) P =
          msymm (Fin (n + 1)) ℚ μ ∧
        ∀ (N : ℕ) (d : (Fin N ⊕ Fin N) →₀ ℕ),
          0 ≤ (aeval (fun k : Fin (n + 1) => elementaryProduct N (k.val + 1)) P).coeff d := by
  sorry

end Mathoverflow475478
