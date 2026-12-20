/-
Copyright 2025 The Formal Conjectures Authors.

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
# Modularity conjecture

The **Modularity conjecture** (also known as the Shimura-Taniyama-Weil conjecture) states that
every rational elliptic curve is modular, meaning that it can be
associated with a modular form. We state the `a_p` version of the conjecture, which relates the
coefficients of the modular form to the number of points on the elliptic curve over finite fields.

We use `E.LFunction p` for the arithmetic coefficient, which is defined using local minimal
Weierstrass equations. Since the conductor of the elliptic curve is not defined here, we compare
the prime coefficients away from the unspecified modular level `N`.

*References:*
- [Wikipedia](https://en.wikipedia.org/wiki/Modularity_theorem)
- [F. Diamond and J. Shurman, *A First Course in Modular Forms*](https://doi.org/10.1007/978-0-387-27226-9)

-/

@[expose] public section

namespace ModularityConjecture

open Complex CongruenceSubgroup ModularFormClass ModularityConjecture UpperHalfPlane
open scoped Real ModularForm CongruenceSubgroup

/-- The `n`-th Fourier coefficient at infinity, using the cusp width $1$ of $\Gamma_0(N)$. -/
noncomputable def modularFormAn (n : ℕ) {N : ℕ} {k : ℤ} (f : CuspForm (Gamma0 N) k) : ℂ :=
  (qExpansion 1 f).coeff n

local notation:73 "a_[" n:0 "]" f:72 => modularFormAn n f

/-- The width-one Fourier expansion recovers the cusp form. -/
@[category test, AMS 11]
theorem modularFormAn_hasSum {N : ℕ} [NeZero N] {k : ℤ} (f : CuspForm (Gamma0 N) k) (τ : ℍ) :
    HasSum (fun n ↦ a_[n]f * Function.Periodic.qParam 1 τ ^ n) (f τ) := by
  simpa only [modularFormAn] using (ModularForm.hasSum_qExpansion f one_pos (by simp) τ)

/-- Reduction of a rational number modulo `p` when its denominator is invertible modulo `p`.
If `p` divides the denominator, the result is zero. -/
def ratRed (q : ℚ) (p : ℕ) : ZMod p :=
  (q.num : ZMod p) * (q.den : ZMod p)⁻¹

/-- The set of points on an elliptic curve over `ZMod n`. -/
def setOfPointsModN (E : WeierstrassCurve ℚ) [E.IsElliptic] (n : ℕ) :=
  {P : ZMod n × ZMod n |
    let ⟨x, y⟩ := P
    y ^ 2 + ratRed E.a₁ n * x * y + ratRed E.a₃ n * y =
      x ^ 3 + ratRed E.a₂ n * x ^ 2 + ratRed E.a₄ n * x + ratRed E.a₆ n}

/-- The set of point `mod n` is finite. -/
instance apFintype (E : WeierstrassCurve ℚ) [E.IsElliptic] (p : ℕ+) :
    Fintype (setOfPointsModN E p) := by
  rw [setOfPointsModN]
  apply Subtype.fintype _

/-- The trace $p + 1 - \#E(\mathbb{F}_p)$ at primes where the supplied equation has integral
coefficients at `p` and nonsingular reduction. The count is affine, so we subtract it from `p`
to account for the point at infinity. At other primes the result can depend on the equation. -/
noncomputable def WeierstrassCurve.ap (E : WeierstrassCurve ℚ) [E.IsElliptic] (p : ℕ) : ℤ :=
  (p : ℤ) - Cardinal.toNat (Cardinal.mk (setOfPointsModN E p))

/-- Since we don't have Hecke operators yet, we define this via the q-expansion coefficients. See
 Proposition 5.8.5 of [diamondshurman2005]. -/
def IsNormalisedEigenform {N : ℕ} {k : ℤ} (f : CuspForm (Gamma0 N) k) : Prop :=
  a_[1]f = 1 ∧
  (∀ (m n : ℕ), m.Coprime n → a_[n * m]f = a_[n]f * a_[m]f) ∧
  (∀ (p r : ℕ), p.Prime → 2 ≤ r → (N : ZMod p) ≠ 0 →
    a_[p ^ r]f = a_[p]f * a_[p ^ (r - 1)]f - p ^ (k - 1) * a_[p ^ (r - 2)]f) ∧
  ∀ (p r : ℕ), p.Prime → 2 ≤ r → (N : ZMod p) = 0 → a_[p ^ r]f = (a_[p]f) ^ r

/-- See theorem 8.8.1 of [diamondshurman2005]. -/
def modularityConjecture (E : WeierstrassCurve ℚ) [E.IsElliptic] : Prop :=
  ∃ (N : ℕ+) (f : CuspForm (Gamma0 N) 2), IsNormalisedEigenform f ∧
    ∀ (p : ℕ), p.Prime → (N : ZMod p) ≠ 0 → a_[p]f = E.LFunction p

/--
The Modularity Theorem (formerly Shimura-Taniyama-Weil conjecture): every elliptic curve
over $\mathbb{Q}$ is modular.
-/
@[category research solved, AMS 11]
theorem modularity_conjecture (E : WeierstrassCurve ℚ) [E.IsElliptic] : modularityConjecture E := by
  sorry

end ModularityConjecture
