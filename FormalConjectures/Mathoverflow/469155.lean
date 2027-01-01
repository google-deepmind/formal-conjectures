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
# Third roots of unity as norms of units in $\mathbb{Q}(\zeta_3, \sqrt[3]{\ell})$

*Reference:* [mathoverflow/469155](https://mathoverflow.net/questions/469155)
asked by user [*kdt*](https://mathoverflow.net/users/116598/kdt)

Let $K = \mathbb{Q}(\zeta_3)$, let $\ell \equiv 1 \pmod 9$ be a prime and let
$L = \mathbb{Q}(\sqrt[3]{\ell}, \zeta_3)$. Then $\zeta_3$ is a norm from $L$ to $K$. The question
asks for which proportion of the primes $\ell \equiv 1 \pmod 9$ the root $\zeta_3$ is the norm of a
unit of $L$, i.e. $\zeta_3 \in N_{L/K}(E_L)$.

Conventions:
* $L$ is the splitting field of $X^3 - \ell$ over `CyclotomicField 3 ℚ`.
* Since $N(u^{-1}) = N(u)^{-1}$, $\zeta_3 \in N_{L/K}(E_L)$ iff some unit of $L$ has norm a
  primitive cube root of unity; this form does not depend on a choice of $\zeta_3$.
* A unit of the ring of integers of $L$ is a nonzero $u \in L$ with $u$ and $u^{-1}$ integral
  over $\mathbb{Z}$.
* The proportion is the limit of the ratio of the counting functions of primes $\ell \le x$.
-/

@[expose] public section

namespace Mathoverflow469155

open Polynomial Filter Topology

/-- `K = ℚ(ζ₃)`. -/
abbrev K := CyclotomicField 3 ℚ

/-- `L = K(∛ℓ) = ℚ(∛ℓ, ζ₃)`, the splitting field of `X³ - ℓ` over `K`. -/
abbrev L (ℓ : ℕ) := (X ^ 3 - C (ℓ : K)).SplittingField

/-- `ζ₃ ∈ N_{L/K}(E_L)`: some unit `u` of the ring of integers of `L` has norm `N_{L/K}(u)` a
primitive cube root of unity. -/
def ZetaIsUnitNorm (ℓ : ℕ) : Prop :=
  ∃ u : L ℓ, u ≠ 0 ∧ IsIntegral ℤ u ∧ IsIntegral ℤ u⁻¹ ∧ IsPrimitiveRoot (Algebra.norm K u) 3

open Classical in
/-- The number of primes `ℓ ≤ x` with `ℓ ≡ 1 (mod 9)` satisfying `P`. -/
noncomputable def countPrimes (P : ℕ → Prop) (x : ℕ) : ℕ :=
  ((Finset.range (x + 1)).filter (fun ℓ => ℓ.Prime ∧ ℓ % 9 = 1 ∧ P ℓ)).card

/-- The first prime `ℓ ≡ 1 (mod 9)` is `19`. -/
@[category test, AMS 11]
theorem countPrimes_true_19 : countPrimes (fun _ => True) 19 = 1 := by
  simp only [countPrimes, and_true]
  decide

/-- The proportion asked for in the question. -/
noncomputable def proportion_zetaIsUnitNorm.answer : ℝ := sorry

/--
For what proportion of the primes $\ell \equiv 1 \pmod 9$ is $\zeta_3$ the norm
$N_{L/K}(u)$ of a unit $u$ of $L = \mathbb{Q}(\sqrt[3]{\ell}, \zeta_3)$, where
$K = \mathbb{Q}(\zeta_3)$?
-/
@[category research open, question value, AMS 11]
theorem proportion_zetaIsUnitNorm :
    Tendsto
      (fun x : ℕ => (countPrimes ZetaIsUnitNorm x : ℝ) / (countPrimes (fun _ => True) x : ℝ))
      atTop (𝓝 proportion_zetaIsUnitNorm.answer) := by
  sorry

end Mathoverflow469155
