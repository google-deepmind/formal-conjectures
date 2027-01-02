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
# Beilinson's regulator conjecture

Let $X$ be a smooth projective variety over $\mathbb{Q}$, and let $i, n \in \mathbb{N}$ satisfy
$n > i/2 + 1$. Write $H^{i+1}_{\mathcal{M}}(X, \mathbb{Q}(n))_{\mathbb{Z}}$ for the integral
subspace of rational motivic cohomology, and write $H^{i+1}_{\mathcal{D}}(X_{\mathbb{R}},
\mathbb{R}(n))$ for real Deligne cohomology. The Beilinson regulator is a $\mathbb{Q}$-linear map
from the integral motivic space to Deligne cohomology.

The regulator conjecture has two parts. First, the $\mathbb{R}$-linear extension of the regulator
is an isomorphism. Second, the determinant of that isomorphism, computed in rational bases, equals
the leading Taylor coefficient of $L(H^i(X), s)$ at $s = i + 1 - n$, up to a nonzero rational
factor.

The conjecture specializes to Dirichlet's class number formula and to Borel's theorem on
$\zeta_K(1-n)$. It is known for modular curves and for certain CM elliptic curves. In general,
even finite-dimensionality of the integral motivic space and injectivity of the extended regulator
remain open.

*References:*
- [Be85] A. A. Beilinson, *Higher regulators and values of $L$-functions*, J. Soviet Math. **30**
  (1985), 2036–2070.
- [RSS88] M. Rapoport, N. Schappacher and P. Schneider, eds., *Beilinson's Conjectures on Special
  Values of $L$-Functions*, Academic Press, 1988.
- [Bl00] S. Bloch, *Higher Regulators, Algebraic $K$-Theory, and Zeta Functions of Elliptic
  Curves*, CRM Monograph Series **11**, AMS, 2000.
- [GHL+26] A. Graham, A. Horawa, P. Lack and Z. Luo, *Classes in $K_2$ of universal elliptic
  curves*, 2026. arXiv:2612.27556.
-/

@[expose] public section

namespace BeilinsonRegulatorConjecture

open TensorProduct

/-- Regulator data for a smooth projective variety over $\mathbb{Q}$ at a noncritical twist. -/
structure BeilinsonRegulatorData where
  /-- The cohomological degree. -/
  i : ℕ
  /-- The Tate twist. -/
  n : ℕ
  /-- The evaluation point is noncritical: $n > i/2 + 1$. -/
  noncritical : 2 * n > i + 2
  /-- The integral motivic cohomology space. -/
  MotivicInt : Type
  [addMotivic : AddCommGroup MotivicInt]
  [modMotivic : Module ℚ MotivicInt]
  /-- Real Deligne cohomology. -/
  Deligne : Type
  [addDeligne : AddCommGroup Deligne]
  [modDeligneR : Module ℝ Deligne]
  [modDeligneQ : Module ℚ Deligne]
  [tower : IsScalarTower ℚ ℝ Deligne]
  [finiteDeligne : FiniteDimensional ℝ Deligne]
  /-- The Beilinson regulator. -/
  reg : MotivicInt →ₗ[ℚ] Deligne
  /-- The $\mathbb{R}$-linear extension of the regulator. -/
  regReal : ℝ ⊗[ℚ] MotivicInt →ₗ[ℝ] Deligne
  regReal_one_tmul : ∀ x, regReal (1 ⊗ₜ x) = reg x
  /-- The leading Taylor coefficient of the $L$-function. -/
  lValueLeading : ℝ
  lValueLeading_ne_zero : lValueLeading ≠ 0
  /-- The regulator determinant in rational bases. -/
  regDet : ℝ

attribute [instance] BeilinsonRegulatorData.addMotivic BeilinsonRegulatorData.modMotivic
  BeilinsonRegulatorData.addDeligne BeilinsonRegulatorData.modDeligneR
  BeilinsonRegulatorData.modDeligneQ BeilinsonRegulatorData.tower
  BeilinsonRegulatorData.finiteDeligne

/-- Two real numbers differ by a nonzero rational factor. -/
def RationalMultiple (a b : ℝ) : Prop :=
  ∃ q : ℚ, q ≠ 0 ∧ a = (q : ℝ) * b

/-- The extended regulator is an isomorphism of real vector spaces. -/
def SatisfiesBeilinsonIsomorphism (D : BeilinsonRegulatorData) : Prop :=
  Function.Bijective D.regReal

/-- The regulator determinant is a nonzero rational multiple of the leading $L$-value. -/
def SatisfiesBeilinsonLValue (D : BeilinsonRegulatorData) : Prop :=
  RationalMultiple D.regDet D.lValueLeading

/-- Every real number is a rational multiple of itself. -/
@[category test, AMS 11 14 19]
theorem rationalMultiple_refl (a : ℝ) : RationalMultiple a a :=
  ⟨1, one_ne_zero, by simp⟩

/-- The rational-multiple relation is symmetric. -/
@[category test, AMS 11 14 19]
theorem rationalMultiple_symm {a b : ℝ} (h : RationalMultiple a b) : RationalMultiple b a := by
  obtain ⟨q, hq, hab⟩ := h
  refine ⟨q⁻¹, inv_ne_zero hq, ?_⟩
  have hqR : (q : ℝ) ≠ 0 := by exact_mod_cast hq
  rw [hab, Rat.cast_inv]
  field_simp [hqR]

/-- The rational-multiple relation is transitive. -/
@[category test, AMS 11 14 19]
theorem rationalMultiple_trans {a b c : ℝ}
    (hab : RationalMultiple a b) (hbc : RationalMultiple b c) : RationalMultiple a c := by
  obtain ⟨q, hq, ha⟩ := hab
  obtain ⟨r, hr, hb⟩ := hbc
  refine ⟨q * r, mul_ne_zero hq hr, ?_⟩
  rw [ha, hb]
  push_cast
  ring

/-- A real number is a rational multiple of zero exactly when it is zero. -/
@[category test, AMS 11 14 19]
theorem rationalMultiple_zero_iff (a : ℝ) : RationalMultiple a 0 ↔ a = 0 := by
  constructor
  · rintro ⟨q, _, ha⟩
    simpa using ha
  · rintro rfl
    exact ⟨1, one_ne_zero, by simp⟩

/-- If the extended regulator is injective, then the regulator itself is injective. -/
@[category test, AMS 11 14 19]
theorem regReal_injective_implies_reg_injective (D : BeilinsonRegulatorData)
    (h : Function.Injective D.regReal) : Function.Injective D.reg := by
  intro x y hxy
  have hker : D.reg (x - y) = 0 := by
    simp [hxy]
  have hreal : D.regReal ((1 : ℝ) ⊗ₜ[ℚ] (x - y)) = D.regReal 0 := by
    rw [D.regReal_one_tmul, hker, map_zero]
  have htmul : (1 : ℝ) ⊗ₜ[ℚ] (x - y) = 0 := h hreal
  have hxy0 : x - y = 0 := by
    by_contra hne
    obtain ⟨φ, hφ⟩ := Module.Projective.exists_dual_eq_one ℚ hne
    have hmap : (1 : ℝ) ⊗ₜ[ℚ] φ (x - y) = 0 := by
      simpa using congrArg (TensorProduct.map LinearMap.id φ) htmul
    rw [hφ] at hmap
    have : (1 : ℝ) = 0 := by
      simpa using congrArg (TensorProduct.rid ℚ ℝ) hmap
    exact one_ne_zero this
  exact sub_eq_zero.mp hxy0

/--
Beilinson's regulator conjecture, isomorphism part. For a smooth projective variety over
$\mathbb{Q}$ and a noncritical twist, the $\mathbb{R}$-linear extension of the regulator is an
isomorphism.
-/
@[category research open, AMS 11 14 19]
theorem beilinson_regulator_isomorphism_conjecture (D : BeilinsonRegulatorData) :
    SatisfiesBeilinsonIsomorphism D := by
  sorry

/--
Beilinson's regulator conjecture, leading-value part. The regulator determinant equals the leading
Taylor coefficient of $L(H^i(X), s)$ at $s = i + 1 - n$, up to a nonzero rational factor.
-/
@[category research open, AMS 11 14 19]
theorem beilinson_regulator_lvalue_conjecture (D : BeilinsonRegulatorData) :
    SatisfiesBeilinsonLValue D := by
  sorry

end BeilinsonRegulatorConjecture
