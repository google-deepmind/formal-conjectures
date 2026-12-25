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

public import Mathlib.Analysis.Analytic.IsolatedZeros
public import Mathlib.Topology.Basic
public import Mathlib.Analysis.Calculus.IteratedDeriv.Defs
public import Mathlib.Analysis.Meromorphic.Basic
public import Mathlib.Analysis.SpecialFunctions.Log.Basic
public import Mathlib.FieldTheory.AbelRuffini
public import Mathlib.FieldTheory.Galois.Basic
public import Mathlib.LinearAlgebra.ExteriorAlgebra.Basic
public import Mathlib.LinearAlgebra.ExteriorAlgebra.OfAlternating
public import Mathlib.LinearAlgebra.Matrix.Determinant.Basic
public import Mathlib.NumberTheory.NumberField.Basic
public import Mathlib.NumberTheory.NumberField.Ideal.Basic
public import Mathlib.NumberTheory.NumberField.InfinitePlace.Basic
public import Mathlib.NumberTheory.NumberField.InfinitePlace.Ramification
public import Mathlib.NumberTheory.NumberField.Units.Basic
public import Mathlib.LinearAlgebra.Dimension.DivisionRing
public import Mathlib.NumberTheory.RamificationInertia.Inertia
public import Mathlib.NumberTheory.RamificationInertia.Ramification
public import Mathlib.RingTheory.Ideal.Norm.AbsNorm
public import Mathlib.RingTheory.SimpleModule.Basic
public import Mathlib.RingTheory.DedekindDomain.AdicValuation

@[expose] public section

/-!
# Shared Definitions for the General Stark Conjectures and Hilbert's 12th Problem

*References:*
- H. M. Stark, *L-functions at s = 1. II. Artin L-functions with rational characters*, Adv. Math. 17 (1975)
- J. Tate, *Les conjectures de Stark sur les fonctions L d'Artin en s = 0*, Birkhäuser (1984)
- K. Rubin, *A Stark conjecture "over ℤ" for abelian L-functions with multiple zeros*, Ann. Inst. Fourier 46 (1996)
-/

namespace StarkHilbert12

open Filter
open scoped NumberField Topology
open NumberField.InfinitePlace

universe u v

/-- A place of a number field $K$: either a finite height-1 prime of $\mathcal{O}_K$ or an infinite place. -/
inductive Place (K : Type u) [Field K] [NumberField K]
  | finite (_v : IsDedekindDomain.HeightOneSpectrum (𝓞 K))
  | infinite (_w : NumberField.InfinitePlace K)

/-- Restriction of a place of $L$ down to $K$. -/
def PlaceLiesOver {K L : Type u} [Field K] [Field L] [Algebra K L]
    [NumberField K] [NumberField L] : Place L → Place K → Prop
  | .finite w, .finite p => Ideal.comap (algebraMap (𝓞 K) (𝓞 L)) w.asIdeal = p.asIdeal
  | .infinite w, .infinite v => NumberField.InfinitePlace.mk (w.embedding.comp (algebraMap K L)) = v
  | _, _ => False

/-- Normalized absolute value $\|\cdot\|_v$ at a place $v$ of $K$ (product formula normalization). -/
noncomputable def placeAbs {K : Type u} [Field K] [NumberField K] :
    Place K → K → ℝ
  | .finite v, x =>
    open Classical in
    let val : WithZero (Multiplicative ℤ) := (v.adicValued (K := K)).v x
    if h : val = 0 then 0
    else (Nat.card (𝓞 K ⧸ v.asIdeal) : ℝ) ^ (WithZero.unzero h).toAdd
  | .infinite w, x =>
    open Classical in
    if w.IsReal then w x else (w x) ^ 2

theorem placeAbs_one {K : Type u} [Field K] [NumberField K] (v : Place K) :
    placeAbs v (1 : K) = 1 := by
  cases v with
  | finite p =>
    have h1 : (p.adicValued (K := K)).v (1 : K) = 1 := (p.adicValued (K := K)).v.map_one
    have hne : (p.adicValued (K := K)).v (1 : K) ≠ 0 := by rw [h1]; exact one_ne_zero
    simp only [placeAbs, hne, ↓reduceDIte]
    have hunz : WithZero.unzero hne = 1 := by
      rw [← WithZero.coe_inj, WithZero.coe_unzero, h1, WithZero.coe_one]
    rw [hunz, toAdd_one, zpow_zero]
  | infinite w =>
    simp only [placeAbs, map_one, one_pow, ite_self]

theorem placeAbs_pos {K : Type u} [Field K] [NumberField K] (v : Place K) (x : Kˣ) :
    0 < placeAbs v (x : K) := by
  cases v with
  | finite p =>
    have hv0 : (p.adicValued (K := K)).v (x : K) ≠ 0 := by
      rw [ne_eq, Valuation.zero_iff]
      exact x.ne_zero
    have hc : (0 : ℝ) < Nat.card (𝓞 K ⧸ p.asIdeal) := Nat.cast_pos.mpr Nat.card_pos
    simp only [placeAbs, hv0, ↓reduceDIte]
    exact zpow_pos hc _
  | infinite w =>
    have hwpos : 0 < w (x : K) := AbsoluteValue.pos w.1 x.ne_zero
    simp only [placeAbs]
    split_ifs <;> positivity

theorem placeAbs_mul {K : Type u} [Field K] [NumberField K] (v : Place K) (x y : Kˣ) :
    placeAbs v ((x * y : Kˣ) : K) = placeAbs v (x : K) * placeAbs v (y : K) := by
  cases v with
  | finite p =>
    have hx0 : (p.adicValued (K := K)).v (x : K) ≠ 0 := by
      rw [ne_eq, Valuation.zero_iff]; exact x.ne_zero
    have hy0 : (p.adicValued (K := K)).v (y : K) ≠ 0 := by
      rw [ne_eq, Valuation.zero_iff]; exact y.ne_zero
    have hxy0 : (p.adicValued (K := K)).v ((x * y : Kˣ) : K) ≠ 0 := by
      rw [ne_eq, Valuation.zero_iff]; exact (x * y).ne_zero
    have hc : (0 : ℝ) < Nat.card (𝓞 K ⧸ p.asIdeal) := Nat.cast_pos.mpr Nat.card_pos
    have hunz : WithZero.unzero hxy0 = WithZero.unzero hx0 * WithZero.unzero hy0 := by
      rw [← WithZero.coe_inj, WithZero.coe_mul, WithZero.coe_unzero, WithZero.coe_unzero,
        WithZero.coe_unzero, Units.val_mul]
      exact (p.adicValued (K := K)).v.map_mul _ _
    simp only [placeAbs, hx0, hy0, hxy0, ↓reduceDIte]
    rw [hunz, toAdd_mul, zpow_add₀ hc.ne']
  | infinite w =>
    simp only [placeAbs, Units.val_mul, map_mul]
    split_ifs <;> ring

/-- Unramifiedness of a finite prime $p$ of $K$ in $L$. -/
def IsUnramifiedAt (K : Type u) (L : Type v) [Field K] [Field L] [Algebra K L]
    [NumberField K] [NumberField L] (p : IsDedekindDomain.HeightOneSpectrum (𝓞 K)) : Prop :=
  ∀ P : IsDedekindDomain.HeightOneSpectrum (𝓞 L),
    Ideal.comap (algebraMap (𝓞 K) (𝓞 L)) P.asIdeal = p.asIdeal →
    P.asIdeal.ramificationIdx (𝓞 K) = 1

/-- Complete splitting of a place $v$ of $K$ in $L$. -/
def PlaceSplitsCompletely (K L : Type u) [Field K] [Field L] [Algebra K L]
    [NumberField K] [NumberField L] : Place K → Prop
  | .finite p =>
    ∀ P : IsDedekindDomain.HeightOneSpectrum (𝓞 L),
      Ideal.comap (algebraMap (𝓞 K) (𝓞 L)) P.asIdeal = p.asIdeal →
      P.asIdeal.ramificationIdx (𝓞 K) = 1 ∧
        P.asIdeal.inertiaDeg (𝓞 K) = 1
  | .infinite v =>
    ∀ w : NumberField.InfinitePlace L,
      w.comap (algebraMap K L) = v → w.IsUnramified K

/-- Genuine arithmetic Frobenius: $\mathrm{Frob}_p \in \mathrm{Gal}(L/K)$ induces $x \mapsto x^{Np}$
    modulo every prime $P$ of $\mathcal{O}_L$ lying over $p$. -/
def IsFrobeniusAt (K : Type u) (L : Type v) [Field K] [Field L] [Algebra K L]
    [NumberField K] [NumberField L]
    (p : IsDedekindDomain.HeightOneSpectrum (𝓞 K)) (frob_p : L ≃ₐ[K] L) : Prop :=
  ∀ P : IsDedekindDomain.HeightOneSpectrum (𝓞 L),
    Ideal.comap (algebraMap (𝓞 K) (𝓞 L)) P.asIdeal = p.asIdeal →
    ∀ x : 𝓞 L,
      Ideal.Quotient.mk P.asIdeal
        (NumberField.RingOfIntegers.mapRingEquiv frob_p.toRingEquiv x) =
      (Ideal.Quotient.mk P.asIdeal x) ^ (Nat.card (𝓞 K ⧸ p.asIdeal))

/-- Ray modulus $\mathfrak{m} = (\mathfrak{m}_0, \mathfrak{m}_\infty)$ of $K$. -/
structure RayModulus (K : Type u) [Field K] [NumberField K] where
  finitePart : Ideal (𝓞 K)
  finitePart_ne_bot : finitePart ≠ ⊥
  infinitePart : Set (NumberField.InfinitePlace K)
  infinitePart_real : ∀ w ∈ infinitePart, w.IsReal

/-- Pinned interface for the $S$-incomplete Artin $L$-function $L_{K,S}(s, \chi)$. -/
structure AbelianLFunctionData (K L : Type u) [Field K] [Field L] [Algebra K L]
    [NumberField K] [NumberField L] (S : Finset (Place K)) where
  eval : (Gal(L/K) →* ℂˣ) → ℂ → ℂ
  meromorphic : ∀ χ, MeromorphicAt (eval χ) 0
  pole_order : (Gal(L/K) →* ℂˣ) → ℕ
  analytic_cleared : ∀ χ, AnalyticOnNhd ℂ (fun s => (s - 1) ^ pole_order χ * eval χ s) Set.univ
  euler_product : ∀ (χ : Gal(L/K) →* ℂˣ) (s : ℂ), 1 < s.re →
    ∃ frob : {p : IsDedekindDomain.HeightOneSpectrum (𝓞 K) // Place.finite p ∉ S} → Gal(L/K),
      (∀ p, IsFrobeniusAt K L p.1 (frob p)) ∧
      HasProd (fun p : {p : IsDedekindDomain.HeightOneSpectrum (𝓞 K) // Place.finite p ∉ S} =>
        (1 - (χ (frob p) : ℂ) * (Nat.card (𝓞 K ⧸ p.1.asIdeal) : ℂ) ^ (-s))⁻¹) (eval χ s)

/-- The order of vanishing at $s = 0$ of an entire function, extracted from its
    analytic germ by `AnalyticAt.exists_eventuallyEq_pow_smul_nonzero_iff`.
    It is $0$ when the function vanishes on a neighbourhood of $0$. -/
noncomputable def vanishingOrder (f : ℂ → ℂ) (hf : AnalyticOnNhd ℂ f Set.univ) : ℕ :=
  open Classical in
  if h : ∀ᶠ s in 𝓝 (0 : ℂ), f s = 0 then 0
  else Classical.choose ((hf 0 (Set.mem_univ 0)).exists_eventuallyEq_pow_smul_nonzero_iff.mpr h)

/-- The vanishing order is certified by the analytic germ: when `f` is not
    identically zero near `0`, `f s = s ^ vanishingOrder f hf * g s` with
    `g` analytic and `g 0 ≠ 0`. -/
theorem vanishingOrder_spec (f : ℂ → ℂ) (hf : AnalyticOnNhd ℂ f Set.univ)
    (hnot : ¬ ∀ᶠ s in 𝓝 (0 : ℂ), f s = 0) :
    ∃ g : ℂ → ℂ, AnalyticAt ℂ g 0 ∧ g 0 ≠ 0 ∧
      ∀ᶠ s in 𝓝 (0 : ℂ), f s = s ^ vanishingOrder f hf * g s := by
  simp only [vanishingOrder, hnot, ↓reduceDIte]
  rcases Classical.choose_spec
      ((hf 0 (Set.mem_univ 0)).exists_eventuallyEq_pow_smul_nonzero_iff.mpr hnot) with
    ⟨g, hg_an, hg_ne, hg_eq⟩
  refine ⟨g, hg_an, hg_ne, ?_⟩
  filter_upwards [hg_eq] with s hs
  simpa using hs

/-- The coefficient of $s^n$ in the Taylor expansion of $f$ at $0$, where
    $n$ is the vanishing order: $f^{(n)}(0)/n!$. -/
noncomputable def leadingCoeff (f : ℂ → ℂ) (hf : AnalyticOnNhd ℂ f Set.univ) : ℂ :=
  iteratedDeriv (vanishingOrder f hf) f 0 / (Nat.factorial (vanishingOrder f hf) : ℂ)

/-- Pinned interface for the $(S, T)$-modified Artin $L$-function $\Theta_{L/K,S,T}(s, \chi)$.
    The vanishing orders and leading coefficients are derived from `eval` by
    `rubinOrderAtZero` and `rubinLeadingCoeff`, not supplied as free fields. -/
structure RubinModifiedLFunctionData (K L : Type u) [Field K] [Field L] [Algebra K L]
    [NumberField K] [NumberField L] (S T : Finset (Place K)) where
  eval : (Gal(L/K) →* ℂˣ) → ℂ → ℂ
  entire : ∀ χ, AnalyticOnNhd ℂ (eval χ) Set.univ
  euler_product_ST : ∀ (χ : Gal(L/K) →* ℂˣ) (s : ℂ), 1 < s.re →
    ∃ (frobS : {p : IsDedekindDomain.HeightOneSpectrum (𝓞 K) // Place.finite p ∉ S} → Gal(L/K))
      (frobT : IsDedekindDomain.HeightOneSpectrum (𝓞 K) → Gal(L/K))
      (L_S_val : ℂ),
      (∀ p, IsFrobeniusAt K L p.1 (frobS p)) ∧
      (∀ q, Place.finite q ∈ T → IsFrobeniusAt K L q (frobT q)) ∧
      HasProd (fun p : {p : IsDedekindDomain.HeightOneSpectrum (𝓞 K) // Place.finite p ∉ S} =>
        (1 - (χ (frobS p) : ℂ) * (Nat.card (𝓞 K ⧸ p.1.asIdeal) : ℂ) ^ (-s))⁻¹) L_S_val ∧
      eval χ s =
        (∏ q ∈ T,
          match q with
          | .finite q₀ =>
            1 - (χ (frobT q₀) : ℂ) * (Nat.card (𝓞 K ⧸ q₀.asIdeal) : ℂ) ^ (1 - s)
          | .infinite _ => 1) * L_S_val

/-- The order of vanishing at $s = 0$ of the modified $L$-function for $\chi$,
    DEFINED from `eval` via the analytic germ. -/
noncomputable def rubinOrderAtZero {K L : Type u} [Field K] [Field L] [Algebra K L]
    [NumberField K] [NumberField L] {S T : Finset (Place K)}
    (D : RubinModifiedLFunctionData K L S T) (χ : Gal(L/K) →* ℂˣ) : ℕ :=
  vanishingOrder (D.eval χ) (D.entire χ)

/-- The coefficient of $s^n$ at $s = 0$ for $n = $ `rubinOrderAtZero`,
    DEFINED as $L^{(n)}(0)/n!$ from `eval`. -/
noncomputable def rubinLeadingCoeff {K L : Type u} [Field K] [Field L] [Algebra K L]
    [NumberField K] [NumberField L] {S T : Finset (Place K)}
    (D : RubinModifiedLFunctionData K L S T) (χ : Gal(L/K) →* ℂˣ) : ℂ :=
  leadingCoeff (D.eval χ) (D.entire χ)

theorem abelianLFunctionData_unique {K L : Type u} [Field K] [Field L] [Algebra K L]
    [NumberField K] [NumberField L] {S : Finset (Place K)}
    (D₁ D₂ : AbelianLFunctionData K L S) (χ : Gal(L/K) →* ℂˣ)
    (hagree : ∀ s : ℂ, 1 < s.re → D₁.eval χ s = D₂.eval χ s) :
    (∀ s : ℂ, s ≠ 1 → D₁.eval χ s = D₂.eval χ s) ∧
      (∀ n : ℕ, iteratedDeriv n (D₁.eval χ) 0 = iteratedDeriv n (D₂.eval χ) 0) := by
  let k := max (D₁.pole_order χ) (D₂.pole_order χ)
  let F₁ : ℂ → ℂ := fun s => (s - 1) ^ k * D₁.eval χ s
  let F₂ : ℂ → ℂ := fun s => (s - 1) ^ k * D₂.eval χ s
  have hpow₁ : AnalyticOnNhd ℂ (fun s : ℂ => (s - 1) ^ (k - D₁.pole_order χ)) Set.univ :=
    ((analyticOnNhd_id.sub analyticOnNhd_const).pow _)
  have hpow₂ : AnalyticOnNhd ℂ (fun s : ℂ => (s - 1) ^ (k - D₂.pole_order χ)) Set.univ :=
    ((analyticOnNhd_id.sub analyticOnNhd_const).pow _)
  have ha₁ : AnalyticOnNhd ℂ F₁ Set.univ := by
    have hsplit : F₁ = fun s =>
        (s - 1) ^ (k - D₁.pole_order χ) * ((s - 1) ^ D₁.pole_order χ * D₁.eval χ s) := by
      ext s
      have hk : k - D₁.pole_order χ + D₁.pole_order χ = k :=
        Nat.sub_add_cancel (le_max_left _ _)
      dsimp only [F₁]
      rw [← mul_assoc, ← pow_add, hk]
    rw [hsplit]
    exact hpow₁.mul (D₁.analytic_cleared χ)
  have ha₂ : AnalyticOnNhd ℂ F₂ Set.univ := by
    have hsplit : F₂ = fun s =>
        (s - 1) ^ (k - D₂.pole_order χ) * ((s - 1) ^ D₂.pole_order χ * D₂.eval χ s) := by
      ext s
      have hk : k - D₂.pole_order χ + D₂.pole_order χ = k :=
        Nat.sub_add_cancel (le_max_right _ _)
      dsimp only [F₂]
      rw [← mul_assoc, ← pow_add, hk]
    rw [hsplit]
    exact hpow₂.mul (D₂.analytic_cleared χ)
  have hU_open : IsOpen {s : ℂ | (1 : ℝ) < s.re} :=
    isOpen_lt continuous_const Complex.continuous_re
  have hU_nhds : {s : ℂ | (1 : ℝ) < s.re} ∈ nhds (2 : ℂ) :=
    hU_open.mem_nhds (by norm_num)
  have hev : ∀ᶠ s in nhds (2 : ℂ), F₁ s = F₂ s := by
    refine Filter.mem_of_superset hU_nhds fun s hs => ?_
    change F₁ s = F₂ s
    dsimp only [F₁, F₂]
    rw [hagree s hs]
  have hFeq : F₁ = F₂ :=
    ha₁.eq_of_frequently_eq ha₂ (hev.filter_mono nhdsWithin_le_nhds).frequently
  have heval : ∀ s : ℂ, s ≠ 1 → D₁.eval χ s = D₂.eval χ s := by
    intro s hs
    have hsub : s - 1 ≠ 0 := sub_ne_zero.mpr hs
    have hmul := congrFun hFeq s
    exact mul_left_cancel₀ (pow_ne_zero k hsub) hmul
  refine ⟨heval, fun n => ?_⟩
  have hnbhd : {s : ℂ | s ≠ 1} ∈ nhds (0 : ℂ) :=
    isOpen_ne.mem_nhds (by norm_num)
  have hevq : D₁.eval χ =ᶠ[nhds (0 : ℂ)] D₂.eval χ :=
    Filter.mem_of_superset hnbhd fun s hs => heval s hs
  exact hevq.iteratedDeriv_eq n

/-- Exact $(S, T)$-modified unit group $U_{L,S,T}$. -/
structure STUnits (K L : Type u) [Field K] [Field L] [Algebra K L]
    [NumberField K] [NumberField L]
    (S T : Finset (Place K)) where
  carrier : Subgroup Lˣ
  is_S_unit : ∀ u ∈ carrier, ∀ (w : IsDedekindDomain.HeightOneSpectrum (𝓞 L)),
    (∀ p : IsDedekindDomain.HeightOneSpectrum (𝓞 K),
      Place.finite p ∈ S → Ideal.comap (algebraMap (𝓞 K) (𝓞 L)) w.asIdeal ≠ p.asIdeal) →
    (w.adicValued (K := L)).v (u : L) = 1
  congruent_one_mod_T : ∀ u ∈ carrier, ∀ (q : IsDedekindDomain.HeightOneSpectrum (𝓞 K)),
    Place.finite q ∈ T →
    ∀ Q : IsDedekindDomain.HeightOneSpectrum (𝓞 L),
      Ideal.comap (algebraMap (𝓞 K) (𝓞 L)) Q.asIdeal = q.asIdeal →
      (Q.adicValued (K := L)).v ((u : L) - 1) < 1
  maximal_ST : ∀ u : Lˣ,
    (∀ (w : IsDedekindDomain.HeightOneSpectrum (𝓞 L)),
      (∀ p : IsDedekindDomain.HeightOneSpectrum (𝓞 K),
        Place.finite p ∈ S → Ideal.comap (algebraMap (𝓞 K) (𝓞 L)) w.asIdeal ≠ p.asIdeal) →
      (w.adicValued (K := L)).v (u : L) = 1) →
    (∀ (q : IsDedekindDomain.HeightOneSpectrum (𝓞 K)), Place.finite q ∈ T →
      ∀ Q : IsDedekindDomain.HeightOneSpectrum (𝓞 L),
        Ideal.comap (algebraMap (𝓞 K) (𝓞 L)) Q.asIdeal = q.asIdeal →
        (Q.adicValued (K := L)).v ((u : L) - 1) < 1) →
    u ∈ carrier
  galois_stable : ∀ (σ : Gal(L/K)) (u : Lˣ),
    u ∈ carrier → Units.map (σ : L →* L) u ∈ carrier
  torsion_free : ∀ u ∈ carrier, ∀ n : ℕ, 0 < n → u ^ n = 1 → u = 1

/-- Logarithmic regulator vector map $u \mapsto (\sum_\sigma \chi(\sigma) \log \|\sigma(u)\|_{w_i})_{i < r}$. -/
noncomputable def rubinLogMap {K L : Type u} [Field K] [Field L] [Algebra K L]
    [NumberField K] [NumberField L] {r : ℕ} (w : Fin r → Place L)
    (U : Subgroup Lˣ) (χ : Gal(L/K) →* ℂˣ) :
    Additive U →+ (Fin r → ℂ) where
  toFun u i := ∑ σ : Gal(L/K), (χ σ : ℂ) *
    (Real.log (placeAbs (w i) (σ ((u.toMul : Lˣ) : L))) : ℂ)
  map_zero' := by
    ext i
    simp [placeAbs_one]
  map_add' u₁ u₂ := by
    ext i
    simp only [Pi.add_apply, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun σ _ => ?_
    have hmul : σ (((Additive.toMul (u₁ + u₂) : U) : Lˣ) : L) =
        ((Units.map (σ : L →* L) (Additive.toMul u₁ : U).1 *
          Units.map (σ : L →* L) (Additive.toMul u₂ : U).1 : Lˣ) : L) := by
      simp [toMul_add, map_mul]
    rw [hmul, placeAbs_mul]
    rw [Real.log_mul (placeAbs_pos _ _).ne' (placeAbs_pos _ _).ne']
    have hcoe : ∀ v : U, ((Units.map (σ : L →* L) v.1 : Lˣ) : L) = σ (v.1 : L) :=
      fun _ => rfl
    rw [hcoe, hcoe]
    push_cast
    ring

/-- Alternating $\mathbb{Z}$-multilinear determinant pairing for the Rubin–Stark regulator. -/
noncomputable def rubinAltMap {K L : Type u} [Field K] [Field L] [Algebra K L]
    [NumberField K] [NumberField L] {r : ℕ} (w : Fin r → Place L)
    (U : Subgroup Lˣ) (χ : Gal(L/K) →* ℂˣ) :
    (Additive U) [⋀^Fin r]→ₗ[ℤ] ℂ :=
  let detC : (Fin r → ℂ) [⋀^Fin r]→ₗ[ℂ] ℂ := Matrix.detRowAlternating
  let detZ : (Fin r → ℂ) [⋀^Fin r]→ₗ[ℤ] ℂ :=
    { toFun := detC
      map_update_add' := fun m i x y => detC.map_update_add m i x y
      map_update_smul' := fun m i c x => by
        have hsm : c • x = (c : ℂ) • x := by ext k; simp [zsmul_eq_mul]
        rw [hsm]
        simp [zsmul_eq_mul]
      map_eq_zero_of_eq' := fun v i j h hij => detC.map_eq_zero_of_eq v h hij }
  detZ.compLinearMap (rubinLogMap w U χ).toIntLinearMap

/-- Canonical Rubin–Stark $r$-th exterior regulator $\bigwedge_{\mathbb{Z}}^r U \to \mathbb{C}$. -/
noncomputable def rubinRegulator {K L : Type u} [Field K] [Field L] [Algebra K L]
    [NumberField K] [NumberField L] {r : ℕ} (w : Fin r → Place L)
    (U : Subgroup Lˣ) (ε_r : ⋀[ℤ]^r (Additive U)) (χ : Gal(L/K) →* ℂˣ) : ℂ :=
  open Classical in
  ExteriorAlgebra.liftAlternating
    (fun k => if hk : k = r then hk ▸ rubinAltMap w U χ else 0)
    (ε_r : ExteriorAlgebra ℤ (Additive U))

/-- Galois action on `Additive U.carrier`. -/
noncomputable def galActAdditive {K L : Type u} [Field K] [Field L] [Algebra K L]
    [NumberField K] [NumberField L] {S T : Finset (Place K)}
    (U : STUnits K L S T) (σ : Gal(L/K)) :
    Additive U.carrier →+ Additive U.carrier where
  toFun u := Additive.ofMul ⟨Units.map (σ : L →* L) (u.toMul : U.carrier).1,
    U.galois_stable σ _ (u.toMul : U.carrier).2⟩
  map_zero' := by ext; simp
  map_add' u₁ u₂ := by ext; simp [toMul_add, map_mul]

/-- Alternating $\mathbb{Z}$-multilinear pairing extracting the $g$-coefficient in $\mathbb{Z}[\mathrm{Gal}(L/K)]$. -/
noncomputable def rubinDualAlt {K L : Type u} [Field K] [Field L] [Algebra K L]
    [NumberField K] [NumberField L]
    {r : ℕ} {S T : Finset (Place K)}
    (U : STUnits K L S T) (ψ : Fin r → (Additive U.carrier →+ ℤ)) (g : Gal(L/K)) :
    (Additive U.carrier) [⋀^Fin r]→ₗ[ℤ] ℤ :=
  let detZ : (Fin r → ℤ) [⋀^Fin r]→ₗ[ℤ] ℤ := Matrix.detRowAlternating
  letI := Classical.decEq Gal(L/K)
  ∑ h ∈ Finset.univ.filter (fun h : Fin r → Gal(L/K) => (List.ofFn h).prod = g),
    detZ.compLinearMap
      { toFun := fun u i => ψ i (galActAdditive U (h i)⁻¹ u)
        map_add' := fun u₁ u₂ => by ext i; simp [map_add]
        map_smul' := fun c u => by ext i; simp [map_zsmul] }

/-- Evaluates the $g$-coefficient of the $\mathbb{Z}[G]$-dual contraction on $\varepsilon_r \in \bigwedge_{\mathbb{Z}}^r U$. -/
noncomputable def rubinDualEval {K L : Type u} [Field K] [Field L] [Algebra K L]
    [NumberField K] [NumberField L]
    {r : ℕ} {S T : Finset (Place K)}
    (U : STUnits K L S T) (ψ : Fin r → (Additive U.carrier →+ ℤ)) (g : Gal(L/K))
    (ε_r : ⋀[ℤ]^r (Additive U.carrier)) : ℤ :=
  open Classical in
  ExteriorAlgebra.liftAlternating
    (fun k => if hk : k = r then hk ▸ rubinDualAlt U ψ g else 0)
    (ε_r : ExteriorAlgebra ℤ (Additive U.carrier))

/-- The character projection $e_\chi = |G|^{-1} \sum_{g \in G} \chi(g)^{-1} g$
    acting on the rational exterior power over $\mathbb{Z}[G]$, tested in the
    explicitly equivalent presentation by the $\mathbb{Z}[G]$-dual contractions
    `rubinDualEval`: $e_\chi \varepsilon = 0$ iff every dual pairing against the
    projected element vanishes. -/
def rubinCharProject {K L : Type u} [Field K] [Field L] [Algebra K L]
    [NumberField K] [NumberField L]
    {r : ℕ} {S T : Finset (Place K)}
    (U : STUnits K L S T) (χ : Gal(L/K) →* ℂˣ)
    (ε : ⋀[ℤ]^r (Additive U.carrier)) : Prop :=
  ∀ (ψ : Fin r → (Additive U.carrier →+ ℤ)) (g : Gal(L/K)),
    (∑ σ : Gal(L/K), (χ σ : ℂ)⁻¹ * (rubinDualEval U ψ (σ * g) ε : ℂ)) = 0

/-- The support condition in Rubin's Conjecture B' for the rational element
    $\varepsilon_r / \mathrm{denom} \in \mathbb{Q} \otimes \bigwedge_{\mathbb{Z}}^r U_{L,S,T}$.
    The vanishing orders and leading coefficients are derived from `eval` by
    `rubinOrderAtZero` and `rubinLeadingCoeff`. Higher character summands satisfy
    $e_\chi \varepsilon_r = 0$ in the rational $\mathbb{Z}[G]$-exterior power;
    on the order-$r$ support the same rational element is used as in the
    regulator equation, with leading coefficient $\Theta^{(r)}(0)/r!$.
    Uniqueness is imposed on rational elements of the $\mathbb{Z}[G]$-lattice
    with the same character projections. -/
structure RubinBPrimeSupport (K L : Type u) [Field K] [Field L] [Algebra K L]
    [NumberField K] [NumberField L] {r : ℕ} (S T : Finset (Place K))
    (U : STUnits K L S T) (LData : RubinModifiedLFunctionData K L S T)
    (w : Fin r → Place L) (denom : ℕ) (ε : ⋀[ℤ]^r (Additive U.carrier)) : Prop where
  denom_pos : 0 < denom
  vanish_higher : ∀ χ : Gal(L/K) →* ℂˣ, r < rubinOrderAtZero LData χ →
    rubinCharProject U χ ε
  leading_on_support : ∀ χ : Gal(L/K) →* ℂˣ, rubinOrderAtZero LData χ = r →
    (Nat.factorial r : ℂ) * ((denom : ℂ)⁻¹ * rubinRegulator w U.carrier ε χ) =
      rubinLeadingCoeff LData χ
  unique_in_lattice : ∀ (denom' : ℕ) (ε' : ⋀[ℤ]^r (Additive U.carrier)),
    0 < denom' →
    (∀ (ψ : Fin r → (Additive U.carrier →+ ℤ)) (g : Gal(L/K)),
      (denom' : ℤ) ∣ rubinDualEval U ψ g ε') →
    (∀ χ : Gal(L/K) →* ℂˣ, r < rubinOrderAtZero LData χ →
      rubinCharProject U χ ε') →
    (∀ χ : Gal(L/K) →* ℂˣ, rubinOrderAtZero LData χ = r →
      (Nat.factorial r : ℂ) * ((denom' : ℂ)⁻¹ * rubinRegulator w U.carrier ε' χ) =
        rubinLeadingCoeff LData χ) →
    (∀ (ψ : Fin r → (Additive U.carrier →+ ℤ)) (g : Gal(L/K)),
      (denom : ℂ)⁻¹ * (rubinDualEval U ψ g ε : ℂ) =
        (denom' : ℂ)⁻¹ * (rubinDualEval U ψ g ε' : ℂ))

/-- Generator package for explicit class field theory / Hilbert's 12th problem. -/
structure ExplicitCFTPackage (K : Type u) [Field K] [NumberField K]
    [Algebra K ℂ] where
  Index : RayModulus K → Type
  evalGen : (m : RayModulus K) → Index m → ℂ
  frobIndex : (m : RayModulus K) →
    IsDedekindDomain.HeightOneSpectrum (𝓞 K) → Index m → Index m

/-- Principal ray-modulus membership $\alpha \equiv 1 \pmod{\mathfrak{m}}^*$ for $\alpha \in \mathcal{O}_K$. -/
def IsRayPrincipalUnit {K : Type u} [Field K] [NumberField K]
    (m : RayModulus K) (α : 𝓞 K) : Prop :=
  α ≠ 0 ∧
  α - 1 ∈ m.finitePart ∧
  IsCoprime (Ideal.span {α}) m.finitePart ∧
  (∀ w ∈ m.infinitePart, 0 < (w.embedding (α : K)).re)

end StarkHilbert12

end
