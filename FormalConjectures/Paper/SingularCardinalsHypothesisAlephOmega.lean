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
# The singular cardinals hypothesis at $\aleph_\omega$

A cardinal $\kappa$ is a strong limit if $2^\lambda<\kappa$ for every cardinal $\lambda<\kappa$.
The question is whether $2^{\aleph_\omega}<\aleph_{\omega_1}$ whenever $\aleph_\omega$ is a strong
limit cardinal.

Shelah proved the weaker bound $2^{\aleph_\omega}<\aleph_{\omega_4}$. The bound $\aleph_{\omega_1}$
remains open. Relative consistency results from large cardinals do not settle the ZFC question.

*References:*
- [Sh94] S. Shelah, *Cardinal arithmetic*, Oxford Logic Guides 29, Oxford University Press, 1994.
- [Mi92] W. J. Mitchell, *On the singular cardinal hypothesis*, Trans. Amer. Math. Soc. **329**
  (1992), 507–530.
- [Wikipedia](https://en.wikipedia.org/wiki/Singular_cardinals_hypothesis)
-/

@[expose] public section

open Cardinal Ordinal

namespace SingularCardinalsHypothesisAlephOmega

/-- A cardinal is a strong limit if it is nonzero and closed under powersets. -/
def IsStrongLimitCardinal (κ : Cardinal) : Prop :=
  κ.IsStrongLimit

/-- $\aleph_0$ is a strong limit cardinal. -/
@[category test, AMS 3]
theorem aleph0_isStrongLimit : IsStrongLimitCardinal ℵ₀ :=
  isStrongLimit_aleph0

/-- A strong limit cardinal strictly bounds the powerset of every smaller cardinal. -/
@[category test, AMS 3]
theorem strongLimit_two_pow_lt {κ μ : Cardinal} (hκ : IsStrongLimitCardinal κ) (hμ : μ < κ) :
    2 ^ μ < κ :=
  hκ.isStrongPrelimit hμ

/-- $\aleph_\omega$ is a singular cardinal. -/
@[category test, AMS 3]
theorem aleph_omega_singular : (ℵ_ ω).IsSingular :=
  isSingular_aleph_omega0

/-- $\aleph_\omega<\aleph_{\omega_1}$. -/
@[category test, AMS 3]
theorem aleph_omega_lt_aleph_omega1 : ℵ_ ω < ℵ_ (ω_ 1) := by
  rw [aleph_lt_aleph, ← omega_zero, omega_lt_omega]
  exact zero_lt_one

/-- Cantor's theorem: $\kappa<2^\kappa$. -/
@[category test, AMS 3]
theorem cantor_lt_two_pow (κ : Cardinal) : κ < 2 ^ κ :=
  cantor κ

/--
If $\aleph_\omega$ is a strong limit cardinal, is $2^{\aleph_\omega}<\aleph_{\omega_1}$?
-/
@[category research open, question, AMS 3]
theorem singular_cardinals_hypothesis_aleph_omega :
    IsStrongLimitCardinal (ℵ_ ω) → (2 : Cardinal) ^ ℵ_ ω < ℵ_ (ω_ 1) := by
  sorry

end SingularCardinalsHypothesisAlephOmega
