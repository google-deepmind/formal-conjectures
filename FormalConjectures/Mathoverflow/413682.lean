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
# Mathoverflow 413682: Squarefree values of separable polynomials over a principal ideal domain

Let $R$ be an infinite principal ideal domain, and let $P\in R[x]$ be a nonconstant polynomial
with no repeated roots, such that the greatest common divisor of all values $P(r)$, for
$r\in R$, is a unit. This file states the conjecture that the set of values of $P$ on $R$
contains infinitely many squarefree elements. The case $R=\mathbb{Z}$ is recorded as a variant.
This is the form of the conjecture stated on MathOverflow, which is a restriction of
Bensimhoun's Conjecture 7.2: that conjecture also allows polynomials in $K[X]$, where $K$ is
the fraction field of $R$, that map $R$ to $R$.

*References:*
- [mathoverflow/413682](https://mathoverflow.net/questions/413682).
- [Be22] M. Bensimhoun, Conjecture 7.2 in arXiv:2112.14711.
  https://arxiv.org/abs/2112.14711.
- [Po03] B. Poonen, *Squarefree values of multivariable polynomials*.
  https://arxiv.org/abs/math/0203292.
- Asked by [*MikeTeX*](https://mathoverflow.net/users/62826/miketex).
-/

@[expose] public section

namespace Mathoverflow413682

open Polynomial in
/-- Let $R$ be an infinite principal ideal domain. Every nonconstant $P\in R[x]$ that is
separable over the fraction field of $R$, and whose values on $R$ have greatest common divisor a
unit, takes infinitely many distinct squarefree values in $R$. -/
@[category research open, AMS 11]
theorem mathoverflow_413682 {R : Type*} [CommRing R] [IsDomain R] [IsPrincipalIdealRing R]
    [Infinite R] :
    ∀ P : R[X], 0 < P.natDegree → (P.map (algebraMap R (FractionRing R))).Separable →
      (∀ d : R, (∀ r : R, d ∣ P.eval r) → IsUnit d) →
      {v : R | (∃ r : R, P.eval r = v) ∧ Squarefree v}.Infinite := by
  sorry

open Polynomial in
/-- The specialization of `mathoverflow_413682` to $\mathbb{Z}$: every nonconstant
$P\in\mathbb{Z}[x]$ that is separable over $\mathbb{Q}$, and whose integer values have greatest
common divisor $1$, takes infinitely many distinct squarefree values. -/
@[category research open, AMS 11]
theorem mathoverflow_413682.variants.int :
    ∀ P : ℤ[X], 0 < P.natDegree → (P.map (Int.castRingHom ℚ)).Separable →
      (∀ d : ℤ, (∀ n : ℤ, d ∣ P.eval n) → IsUnit d) →
      {v : ℤ | (∃ n : ℤ, P.eval n = v) ∧ Squarefree v}.Infinite := by
  sorry

end Mathoverflow413682
