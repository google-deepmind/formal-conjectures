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
# Mathoverflow 262745

Does every finite group $\Gamma$ of order $p^n$ ($p$ prime) occur as the group $G(\mathbb{F}_p)$
of $\mathbb{F}_p$-rational points of a connected $n$-dimensional unipotent algebraic group $G$ over
$\mathbb{F}_p$? (Over the perfect field $\mathbb{F}_p$, every smooth connected unipotent algebraic
group is $\mathbb{F}_p$-split of underlying scheme $\mathbb{A}^n_{\mathbb{F}_p}$ with
$|G(\mathbb{F}_p)| = p^n$, so such groups correspond to polynomial group laws on
$\mathbb{A}^n_{\mathbb{F}_p}$ of bounded $p$-power exponent over $\overline{\mathbb{F}}_p$.)

The question was posed on February 21, 2017 and edited on July 15, 2025 (with a conjecture that the
dihedral group $D_{16}$ of order $16$ is a counterexample; see also the discussion on
[mathoverflow/498176](https://mathoverflow.net/questions/498176) of July 25, 2025), and was posed
independently earlier on July 3, 2011 (unedited) as
[mathoverflow/69397](https://mathoverflow.net/questions/69397) by
[*Georges*](https://mathoverflow.net/users/16142/georges). The answer is **no**: no finite group of
order $16 = 2^4$ and nilpotency class $3$ (namely $D_{16}$, $SD_{16}$, and $Q_{16}$) arises as
$G(\mathbb{F}_2)$ for any $4$-dimensional unipotent algebraic group $G$ over $\mathbb{F}_2$,
whereas every group of order dividing $8 = 2^3$ (in particular $D_8 \cong U_3(\mathbb{F}_2)$) is
realizable. The odd-prime case and the remaining class-$2$ groups of order $16$ stay open.

*References:*
- [mathoverflow/262745](https://mathoverflow.net/questions/262745) asked by
  [*David E Speyer*](https://mathoverflow.net/users/297/david-e-speyer)
- [mathoverflow/69397](https://mathoverflow.net/questions/69397) asked by
  [*Georges*](https://mathoverflow.net/users/16142/georges)
-/

@[expose] public section

namespace Mathoverflow262745

/-- Polynomial multiplication law in `n` affine coordinates over `ZMod p`. -/
abbrev MulPolynomial (p n : ℕ) :=
  Fin n → MvPolynomial (Fin n ⊕ Fin n) (ZMod p)

/-- Polynomial inversion law in `n` affine coordinates over `ZMod p`. -/
abbrev InvPolynomial (p n : ℕ) :=
  Fin n → MvPolynomial (Fin n) (ZMod p)

/-- Coordinatewise evaluation of a polynomial multiplication law over a commutative ring `K`. -/
def evalMul {p n : ℕ} {K : Type} [CommRing K] (coeff : ZMod p →+* K)
    (m : MulPolynomial p n) (x y : Fin n → K) : Fin n → K :=
  fun i => MvPolynomial.eval₂ coeff (Sum.elim x y) (m i)

/-- Coordinatewise evaluation of a polynomial inversion law over a commutative ring `K`. -/
def evalInv {p n : ℕ} {K : Type} [CommRing K] (coeff : ZMod p →+* K)
    (inv : InvPolynomial p n) (x : Fin n → K) : Fin n → K :=
  fun i => MvPolynomial.eval₂ coeff x (inv i)

/-- Iterated right multiplication `x ^ k` with respect to `identity` and `mul`. -/
def productPower {A : Type} (identity : A) (mul : A → A → A) (x : A) : ℕ → A
  | 0 => identity
  | k + 1 => mul (productPower identity mul x k) x

/-- An `n`-dimensional unipotent polynomial group law over `ZMod p`, tested over
`AlgebraicClosure (ZMod p)` with a common `p`-power exponent. -/
def IsUnipotentGroupLaw {p n : ℕ} [Fact p.Prime]
    (m : MulPolynomial p n) (inv : InvPolynomial p n) : Prop :=
  let coeff := algebraMap (ZMod p) (AlgebraicClosure (ZMod p))
  let mul := evalMul coeff m
  let inverse := evalInv coeff inv
  (∀ x y z, mul (mul x y) z = mul x (mul y z)) ∧
  (∀ x, mul 0 x = x ∧ mul x 0 = x ∧
    mul (inverse x) x = 0 ∧ mul x (inverse x) = 0) ∧
  ∃ k : ℕ, ∀ x, productPower 0 mul x (p ^ k) = 0

set_option linter.style.formal_proof_palomar false in
/-- Negative resolution of MathOverflow 262745 and MathOverflow 69397: not every finite group of
order `p ^ n` occurs as the `ZMod p`-points of an `n`-dimensional unipotent algebraic group over
`ZMod p`. -/
@[category research solved, question, AMS 14 20, formal_proof using lean4 at
  "https://github.com/shubhamphal/mathoverflow-262745/blob/faec403821c4d8f35506234e7f7ecb499c6155e6/Mathoverflow262745.lean#L8512"]
theorem mathoverflow_262745 :
    ¬ (∀ (p n : ℕ) [Fact p.Prime] (Γ : Type) [Group Γ] [Finite Γ],
        Nat.card Γ = p ^ n →
        ∃ (m : MulPolynomial p n) (inv : InvPolynomial p n),
          IsUnipotentGroupLaw m inv ∧
          ∃ e : Γ ≃ (Fin n → ZMod p), ∀ x y,
            e (x * y) = evalMul (RingHom.id (ZMod p)) m (e x) (e y)) := by
  sorry

set_option linter.style.formal_proof_palomar false in
/-- Speyer's conjecture: the dihedral group `D_{16}` (`DihedralGroup 8`, of order `16 = 2 ^ 4`) is
not the `ZMod 2`-points of any `4`-dimensional unipotent algebraic group over `ZMod 2`. -/
@[category research solved, AMS 14 20, formal_proof using lean4 at
  "https://github.com/shubhamphal/mathoverflow-262745/blob/faec403821c4d8f35506234e7f7ecb499c6155e6/Mathoverflow262745.lean#L8384"]
theorem mathoverflow_262745.variants.dihedral16_not_unipotent :
    ¬ ∃ (m : MulPolynomial 2 4) (inv : InvPolynomial 2 4),
      @IsUnipotentGroupLaw 2 4 ⟨Nat.prime_two⟩ m inv ∧
      ∃ e : DihedralGroup 8 ≃ (Fin 4 → ZMod 2), ∀ x y,
        e (x * y) = evalMul (RingHom.id (ZMod 2)) m (e x) (e y) := by
  sorry

set_option linter.style.formal_proof_palomar false in
/-- No finite group `Γ` of order `16 = 2 ^ 4` and nilpotency class `3` (namely `D_{16}`, `SD_{16}`,
and `Q_{16}`) occurs as the `ZMod 2`-points of a `4`-dimensional unipotent algebraic group over
`ZMod 2`. -/
@[category research solved, AMS 14 20, formal_proof using lean4 at
  "https://github.com/shubhamphal/mathoverflow-262745/blob/faec403821c4d8f35506234e7f7ecb499c6155e6/Mathoverflow262745.lean#L8366"]
theorem mathoverflow_262745.variants.not_unipotent_of_order16_class3 (Γ : Type) [Group Γ]
    (hcls : ∃ x y z : Γ, x * (y * z * y⁻¹ * z⁻¹) ≠ (y * z * y⁻¹ * z⁻¹) * x) :
    ¬ ∃ (m : MulPolynomial 2 4) (inv : InvPolynomial 2 4),
      @IsUnipotentGroupLaw 2 4 ⟨Nat.prime_two⟩ m inv ∧
      ∃ e : Γ ≃ (Fin 4 → ZMod 2), ∀ x y,
        e (x * y) = evalMul (RingHom.id (ZMod 2)) m (e x) (e y) := by
  sorry

set_option linter.style.formal_proof_palomar false in
/-- Sharpness at order `8 = 2 ^ 3`: the dihedral group `D_8` (`DihedralGroup 4`) is realized as the
`ZMod 2`-points of the `3`-dimensional Heisenberg unipotent group `U_3` over `ZMod 2`. -/
@[category research solved, AMS 14 20, formal_proof using lean4 at
  "https://github.com/shubhamphal/mathoverflow-262745/blob/faec403821c4d8f35506234e7f7ecb499c6155e6/Mathoverflow262745.lean#L8407"]
theorem mathoverflow_262745.variants.dihedral8_unipotent_realizable :
    have : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
    Nat.card (DihedralGroup 4) = 2 ^ 3 ∧
    ∃ (m : MulPolynomial 2 3) (inv : InvPolynomial 2 3),
      IsUnipotentGroupLaw m inv ∧
      ∃ e : DihedralGroup 4 ≃ (Fin 3 → ZMod 2), ∀ x y,
        e (x * y) = evalMul (RingHom.id (ZMod 2)) m (e x) (e y) := by
  sorry

end Mathoverflow262745
