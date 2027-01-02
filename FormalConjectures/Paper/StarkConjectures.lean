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

@[expose] public section

/-!
# The Abelian Rank-1 Stark Conjecture and the Rubin–Stark Conjecture

*References:*
- H. M. Stark, *L-functions at s = 1. II. Artin L-functions with rational characters*, Adv. Math. 17 (1975)
- J. Tate, *Les conjectures de Stark sur les fonctions L d'Artin en s = 0*, Birkhäuser (1984)
- K. Rubin, *A Stark conjecture "over ℤ" for abelian L-functions with multiple zeros*, Ann. Inst. Fourier 46 (1996)
-/

namespace StarkConjectures

open scoped NumberField
open StarkHilbert12

universe u

/-- **Rank-1 Abelian Stark Conjecture** over an arbitrary number field $K$.
    The absolute-value conditions are those of Tate IV.2.1: for $|S| \ge 3$ the
    unit has absolute value $1$ away from $v_0$, and for $S = \{v_0, v_1\}$ its
    absolute value is constant on the places over $v_1$. -/
@[category research open, AMS 11]
theorem abelian_stark_rank1 (K : Type u) [Field K] [NumberField K] :
    ∀ (L : Type u) [Field L] [Algebra K L] [NumberField L]
      [IsGalois K L] (_ : ∀ g h : Gal(L/K), g.trans h = h.trans g)
      (S : Finset (Place K)) (LData : AbelianLFunctionData K L S)
      (v₀ : Place K) (_ : v₀ ∈ S) (_ : PlaceSplitsCompletely K L v₀)
      (w₀ : Place L) (_ : PlaceLiesOver w₀ v₀),
      (∀ w : NumberField.InfinitePlace K, Place.infinite w ∈ S) →
      (∀ p : IsDedekindDomain.HeightOneSpectrum (𝓞 K),
        ¬ IsUnramifiedAt K L p → Place.finite p ∈ S) →
      2 ≤ S.card →
      let wL : ℕ := NumberField.Units.torsionOrder L
      ∃ ε : Lˣ,
        (∀ (w : IsDedekindDomain.HeightOneSpectrum (𝓞 L)),
          (∀ p : IsDedekindDomain.HeightOneSpectrum (𝓞 K),
            Place.finite p ∈ S → Ideal.comap (algebraMap (𝓞 K) (𝓞 L)) w.asIdeal ≠ p.asIdeal) →
          (w.adicValued (K := L)).v (ε : L) = 1) ∧
        (∀ χ : Gal(L/K) →* ℂˣ,
          deriv (LData.eval χ) 0 =
            - (1 / (wL : ℂ)) * ∑ σ : Gal(L/K),
              (χ σ : ℂ) * (Real.log (placeAbs w₀ (σ (ε : L))) : ℂ)) ∧
        (∃ (E : Type u) (_ : Field E) (_ : Algebra L E) (_ : Algebra K E)
          (_ : IsScalarTower K L E) (_ : IsGalois K E),
          (∀ g h : E ≃ₐ[K] E, g.trans h = h.trans g) ∧
          (∃ root : E, root ^ wL = algebraMap L E (ε : L))) ∧
        -- Tate IV.2.1. When |S| >= 3 the unit has absolute value 1 at every
        -- place of L not lying over v0, including the infinite places. When
        -- S = {v0, v1} its absolute value is constant over the places above v1.
        (3 ≤ S.card → ∀ w' : Place L, ¬ PlaceLiesOver w' v₀ →
          placeAbs w' (ε : L) = 1) ∧
        (S.card = 2 → ∀ v₁ : Place K, v₁ ∈ S → v₁ ≠ v₀ →
          ∀ w' w'' : Place L, PlaceLiesOver w' v₁ → PlaceLiesOver w'' v₁ →
            placeAbs w' (ε : L) = placeAbs w'' (ε : L)) := by
  sorry

/-- **Rubin–Stark Conjecture** (arbitrary rank $r \ge 0$) over an arbitrary
    number field $K$. The exterior algebra is taken over $\mathbb Z$; the
    integral lattice of the rational exterior power over $\mathbb Z[G]$ is
    modeled by integrality of the $\mathbb Z[G]$-dual contractions after
    clearing the common denominator `denom`, and the same rational element
    $\varepsilon_r / \mathrm{denom}$ appears in both the regulator equation
    and `RubinBPrimeSupport`. Vanishing orders and leading coefficients are
    defined from `LData_ST.eval` by `rubinOrderAtZero` and `rubinLeadingCoeff`. -/
@[category research open, AMS 11]
theorem rubin_stark (K : Type u) [Field K] [NumberField K] :
    ∀ (L : Type u) [Field L] [Algebra K L] [NumberField L]
      [IsGalois K L] (_ : ∀ g h : Gal(L/K), g.trans h = h.trans g)
      (r : ℕ) (S T : Finset (Place K))
      (_ : Disjoint S T)
      (_ : ∀ w : NumberField.InfinitePlace K, Place.infinite w ∈ S)
      (_ : ∀ p : IsDedekindDomain.HeightOneSpectrum (𝓞 K),
        ¬ IsUnramifiedAt K L p → Place.finite p ∈ S)
      (_ : r + 1 ≤ S.card)
      (v : Fin r → Place K) (_ : Function.Injective v)
      (_ : ∀ i, v i ∈ S ∧ PlaceSplitsCompletely K L (v i))
      (w : Fin r → Place L) (_ : ∀ i, PlaceLiesOver (w i) (v i))
      (U : STUnits K L S T)
      (LData_ST : RubinModifiedLFunctionData K L S T),
      if r = 0 then
        ∃ θ : Gal(L/K) → ℤ,
          ∀ χ : Gal(L/K) →* ℂˣ,
            (∑ g : Gal(L/K), (θ g : ℂ) * (χ g : ℂ)) = LData_ST.eval χ 0
      else
        ∃ (denom : ℕ) (ε_r : ⋀[ℤ]^r (Additive U.carrier)),
          0 < denom ∧
          (∀ (ψ : Fin r → (Additive U.carrier →+ ℤ)) (g : Gal(L/K)),
            (denom : ℤ) ∣ rubinDualEval U ψ g ε_r) ∧
          (∀ χ : Gal(L/K) →* ℂˣ,
            (Nat.factorial r : ℂ) * ((denom : ℂ)⁻¹ * rubinRegulator w U.carrier ε_r χ) =
              iteratedDeriv r (LData_ST.eval χ) 0) ∧
          RubinBPrimeSupport K L S T U LData_ST w denom ε_r := by
  sorry

end StarkConjectures

end
