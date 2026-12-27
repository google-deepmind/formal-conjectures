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
# Mathoverflow 413682: Squarefree values of separable integer polynomials

Let $P\in\mathbb{Z}[x]$ be a nonconstant polynomial with no repeated roots, and suppose that
the greatest common divisor of all values $P(n)$, for $n\in\mathbb{Z}$, is $1$. This file states
the conjecture that the set of values of $P$ on $\mathbb{Z}$ contains infinitely many squarefree
integers. This is the restriction to $\mathbb{Z}$ of a conjecture of Bensimhoun.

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
/-- Every nonconstant $P\in\mathbb{Z}[x]$ that is separable over $\mathbb{Q}$, and whose integer
values have greatest common divisor $1$, takes infinitely many distinct squarefree values. -/
@[category research open, AMS 11]
theorem mathoverflow_413682 :
    ∀ P : ℤ[X], 0 < P.natDegree → (P.map (Int.castRingHom ℚ)).Separable →
      (∀ d : ℤ, (∀ n : ℤ, d ∣ P.eval n) → IsUnit d) →
      {v : ℤ | (∃ n : ℤ, P.eval n = v) ∧ Squarefree v}.Infinite := by
  sorry

end Mathoverflow413682
