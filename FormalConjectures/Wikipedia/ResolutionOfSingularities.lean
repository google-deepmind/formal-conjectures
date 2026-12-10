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
# Resolution of singularities

A variety $X$ over a field $k$ admits a resolution of singularities if there is a smooth
$k$-variety $Y$ and a proper birational morphism $Y \to X$. Hironaka proved that every variety
over a field of characteristic zero admits one. In positive characteristic this is known over a
perfect field in dimension at most three, and is open from dimension four on. Perfectness of $k$
cannot be dropped from the statement in this form: over an imperfect field it fails already in
dimension zero, see `exists_not_hasResolution_of_not_perfectField` below. Over an arbitrary field
one asks instead that $Y$ be regular.

*References:*
* [Wikipedia](https://en.wikipedia.org/wiki/Resolution_of_singularities)
* [Hir1964] H. Hironaka, Resolution of singularities of an algebraic variety over a field of
  characteristic zero, [I](https://doi.org/10.2307/1970486) and
  [II](https://doi.org/10.2307/1970547), Ann. of Math. 79 (1964), 109--203 and 205--326.
* [Kol2007] J. Kollár, [Resolution of singularities -- Seattle
  lecture](https://arxiv.org/abs/math/0508332), Theorem 36.
* [Hau2010] H. Hauser, [On the problem of resolution of singularities in positive characteristic
  (or: a proof we are still waiting for)](https://doi.org/10.1090/S0273-0979-09-01274-9),
  Bull. Amer. Math. Soc. 47 (2010), 1--30.
* [Lip1978] J. Lipman, [Desingularization of two-dimensional
  schemes](https://doi.org/10.2307/1971141), Ann. of Math. 107 (1978), 151--207.
* [CP2008] V. Cossart and O. Piltant, [Resolution of singularities of threefolds in positive
  characteristic I](https://doi.org/10.1016/j.jalgebra.2008.03.032), J. Algebra 320 (2008),
  1051--1082.
* [CP2009] V. Cossart and O. Piltant, [Resolution of singularities of threefolds in positive
  characteristic II](https://doi.org/10.1016/j.jalgebra.2008.11.030), J. Algebra 321 (2009),
  1836--1976.
* [CP2019] V. Cossart and O. Piltant, [Resolution of singularities of arithmetical
  threefolds](https://doi.org/10.1016/j.jalgebra.2019.02.017), J. Algebra 529 (2019), 268--535.
-/

@[expose] public section

open CategoryTheory

universe u

namespace AlgebraicGeometry

/--
A scheme `X` over a base `S` with structure morphism `sX : X ⟶ S` admits a *resolution of
singularities* if there is an integral scheme `Y`, smooth over `S`, together with a proper
morphism `f : Y ⟶ X` that is birational over `X`, i.e. that restricts to an isomorphism between
dense open subschemes of `Y` and of `X`.
-/
def Scheme.HasResolution {S X : Scheme.{u}} (sX : X ⟶ S) : Prop :=
  ∃ (Y : Scheme.{u}) (f : Y ⟶ X),
    IsIntegral Y ∧ IsProper f ∧ Smooth (f ≫ sX) ∧ Scheme.BirationalOver f (𝟙 X)

/-- A scheme that is already smooth over the base is its own resolution. -/
@[category test, AMS 14]
theorem Scheme.hasResolution_of_smooth {S X : Scheme.{u}} (sX : X ⟶ S) [IsIntegral X]
    [Smooth sX] : Scheme.HasResolution sX :=
  ⟨X, 𝟙 X, ‹_›, inferInstance, by rwa [Category.id_comp], .refl _⟩

/--
A proper birational morphism onto a scheme is surjective. In particular a resolution of
singularities is onto, which is what rules out the inclusion of the smooth locus of `X` as a
trivial solution.
-/
@[category API, AMS 14]
theorem Scheme.surjective_of_birationalOver_id {X Y : Scheme.{u}} (f : Y ⟶ X) [IsProper f]
    (hf : Scheme.BirationalOver f (𝟙 X)) : Function.Surjective f.base := by
  obtain ⟨g, hg⟩ := hf
  have hfg : ∀ u, f.base (g.source.ι.base u) = g.target.ι.base (g.iso.hom.base u) := fun u => by
    simpa using (congrArg (fun m : (g.source : Scheme) ⟶ X => m.base u) hg).symm
  have hdense : Dense (Set.range f.base) := by
    refine g.dense_target.mono ?_
    rintro x hx
    obtain ⟨u, hu⟩ := g.iso.hom.homeomorph.surjective ⟨x, hx⟩
    exact ⟨g.source.ι.base u, by rw [hfg u]; exact congrArg Subtype.val hu⟩
  rw [← Set.range_eq_univ, ← f.isClosedMap.isClosed_range.closure_eq, hdense.closure_eq]

/--
**Resolution of singularities in positive characteristic.**
Let $k$ be a perfect field of characteristic $p > 0$ and let $X$ be an integral scheme that is
separated and of finite type over $k$. Then there is an integral scheme $Y$ that is smooth over
$k$ together with a proper birational morphism $Y \to X$.

This is open from dimension four on; see [Hau2010]. Perfectness of $k$ is needed for the
conclusion as stated; see `exists_not_hasResolution_of_not_perfectField`.
-/
@[category research open, AMS 14]
theorem resolution_of_singularities (k : Type u) [Field k] [PerfectField k] (p : ℕ)
    [Fact p.Prime] [CharP k p] {X : Scheme.{u}} (sX : X ⟶ Spec (.of k)) [IsIntegral X]
    [LocallyOfFiniteType sX] [QuasiCompact sX] [IsSeparated sX] :
    Scheme.HasResolution sX := by
  sorry

/--
**Hironaka's theorem.** Every integral scheme that is separated and of finite type over a field
of characteristic zero admits a resolution of singularities. This is the main theorem of
[Hir1964]; see [Kol2007], Theorem 36, for a statement in the generality used here.
-/
@[category research solved, AMS 14]
theorem resolution_of_singularities_of_charZero (k : Type u) [Field k] [CharZero k]
    {X : Scheme.{u}} (sX : X ⟶ Spec (.of k)) [IsIntegral X] [LocallyOfFiniteType sX]
    [QuasiCompact sX] [IsSeparated sX] :
    Scheme.HasResolution sX := by
  sorry

/--
Resolution of singularities holds in dimension at most three over any perfect field. In
characteristic zero this is [Hir1964]. In positive characteristic, dimension at most two is
[Lip1978] and dimension three is due to Cossart and Piltant: [CP2008] and [CP2009] prove it for
quasi-projective varieties over a field that is differentially finite over a perfect subfield,
and [CP2019], Theorem 1.1, removes both restrictions, resolving every reduced separated
Noetherian quasi-excellent scheme of dimension at most three in any characteristic. That theorem
gives an everywhere regular source, which over a perfect field is the same as a smooth one. The
problem is open in positive characteristic from dimension four on.
-/
@[category research solved, AMS 14]
theorem resolution_of_singularities_of_topologicalKrullDim_le_three (k : Type u) [Field k]
    [PerfectField k] {X : Scheme.{u}} (sX : X ⟶ Spec (.of k)) [IsIntegral X]
    [LocallyOfFiniteType sX] [QuasiCompact sX] [IsSeparated sX]
    (hX : topologicalKrullDim X ≤ 3) :
    Scheme.HasResolution sX := by
  sorry

/--
**Resolution of singularities fails over imperfect fields.**
If the field $k$ is not perfect, then there is an integral scheme $X$ of dimension zero that is
separated and of finite type over $k$ and has no resolution of singularities: no integral scheme
smooth over $k$ admits a proper birational morphism to $X$.

A witness: $k$ has characteristic $p > 0$ and there is some $a \in k \setminus k^p$. Take
$X = \operatorname{Spec} k(a^{1/p})$. Every integral scheme birational to $X$ has function field
$k(a^{1/p})$, which is not separable over $k$, whereas the function field of an integral scheme
smooth over $k$ is separable over $k$.

So the hypothesis `PerfectField k` cannot be dropped from `resolution_of_singularities` or from
`resolution_of_singularities_of_topologicalKrullDim_le_three`.
-/
@[category textbook, AMS 14]
theorem exists_not_hasResolution_of_not_perfectField (k : Type u) [Field k]
    (hk : ¬ PerfectField k) :
    ∃ (X : Scheme.{u}) (sX : X ⟶ Spec (.of k)), IsIntegral X ∧ LocallyOfFiniteType sX ∧
      QuasiCompact sX ∧ IsSeparated sX ∧ topologicalKrullDim X = 0 ∧
      ¬ Scheme.HasResolution sX := by
  let p := ringChar k
  have hp0 : p ≠ 0 := fun h0 =>
    hk (have : CharP k 0 := ⟨by simpa [p, h0] using ringChar.spec k⟩
      have : CharZero k := CharP.charP_to_charZero k
      inferInstance)
  have hp : p.Prime := (CharP.char_is_prime_or_zero k p).resolve_right hp0
  have : Fact p.Prime := ⟨hp⟩
  have : CharP k p := ⟨ringChar.spec k⟩
  have ha : ∃ a : k, ∀ b : k, b ^ p ≠ a := by
    by_contra hall; push Not at hall
    have : PerfectRing k p := PerfectRing.ofSurjective k p (fun a => hall a)
    exact hk (PerfectRing.toPerfectField k p)
  obtain ⟨a, ha⟩ := ha
  let P : Polynomial k := Polynomial.X ^ p - Polynomial.C a
  have hP : Irreducible P := X_pow_sub_C_irreducible_of_prime hp ha
  have : Fact (Irreducible P) := ⟨hP⟩
  let K : Type u := AdjoinRoot P
  let X : Scheme.{u} := Spec (.of K)
  let sX : X ⟶ Spec (.of k) := Spec.map (CommRingCat.ofHom (algebraMap k K))
  have hft : LocallyOfFiniteType sX := by
    rw [HasRingHomProperty.Spec_iff (P := @LocallyOfFiniteType)]
    have : Algebra.FiniteType k K :=
      Algebra.FiniteType.of_surjective (Ideal.Quotient.mkₐ k (Ideal.span {P}))
        Ideal.Quotient.mk_surjective
    exact RingHom.finiteType_algebraMap.mpr this
  have hX_sub : Subsingleton X := by
    change Subsingleton (PrimeSpectrum K); infer_instance
  have hX_ne : Nonempty X := by
    change Nonempty (PrimeSpectrum K); infer_instance
  have hdim : topologicalKrullDim X = 0 := by
    have : Subsingleton (TopologicalSpace.IrreducibleCloseds X) :=
      ⟨fun A B => by
        ext x
        obtain ⟨a, ha⟩ := A.isIrreducible.nonempty
        obtain ⟨b, hb⟩ := B.isIrreducible.nonempty
        exact ⟨fun _ => Subsingleton.elim x b ▸ hb, fun _ => Subsingleton.elim x a ▸ ha⟩⟩
    obtain ⟨x₀⟩ := hX_ne
    let : Unique (TopologicalSpace.IrreducibleCloseds X) :=
      ⟨⟨⟨Set.univ, ⟨⟨x₀, trivial⟩, fun _ _ _ _ ⟨a, _, ha⟩ ⟨b, _, hb⟩ =>
        ⟨x₀, trivial, Subsingleton.elim x₀ a ▸ ha, Subsingleton.elim x₀ b ▸ hb⟩⟩,
        isClosed_univ⟩⟩, fun _ => Subsingleton.elim _ _⟩
    exact Order.krullDim_eq_zero_of_unique
  refine ⟨X, sX, inferInstance, hft, inferInstance, inferInstance, hdim, ?_⟩
  rintro ⟨Y, f, _, _, hsm, ⟨g, hg⟩⟩
  have htop : g.target = ⊤ := by
    ext x
    refine ⟨fun _ => trivial, fun _ => ?_⟩
    obtain ⟨y, hy⟩ := g.dense_target.nonempty
    rwa [Subsingleton.elim x y]
  have : IsIso g.target.ι := by
    rw [htop]; exact (X.topIso).isIso_hom
  have hsX_eq : sX = inv g.target.ι ≫ g.iso.inv ≫ g.source.ι ≫ (f ≫ sX) := by
    have hg' : (g.iso.hom ≫ g.target.ι : (g.source : Scheme) ⟶ X) = g.source.ι ≫ f := by
      unfold Scheme.PartialIso.IsOver at hg
      simpa only [Category.comp_id] using hg
    rw [← Category.assoc g.source.ι, ← hg', ← Category.assoc g.iso.inv, Iso.inv_hom_id_assoc,
      IsIso.inv_hom_id_assoc]
  have hsX_sm : Smooth sX := by
    rw [hsX_eq]; infer_instance
  rw [HasRingHomProperty.Spec_iff (P := @Smooth)] at hsX_sm
  have : Algebra.Smooth k K := RingHom.smooth_algebraMap.mp hsX_sm
  let I₂ : Ideal (Polynomial k) := Ideal.span {P ^ 2}
  let B := Polynomial k ⧸ I₂
  let mkB : Polynomial k →ₐ[k] B := Ideal.Quotient.mkₐ k I₂
  let J : Ideal B := Ideal.span {mkB P}
  have hJ2 : J ^ 2 = ⊥ := by
    rw [Ideal.span_singleton_pow, eq_bot_iff]
    intro x hx
    rw [Ideal.mem_span_singleton] at hx
    obtain ⟨c, rfl⟩ := hx
    have h0 : mkB P ^ 2 = 0 := by
      rw [← map_pow, Ideal.Quotient.mkₐ_eq_mk, Ideal.Quotient.eq_zero_iff_mem]
      exact Ideal.subset_span rfl
    simp [h0]
  let π : K →ₐ[k] B ⧸ J := AdjoinRoot.liftAlgHom P (Algebra.ofId k (B ⧸ J))
    (Ideal.Quotient.mk J (mkB Polynomial.X)) (by
      have hval : Polynomial.eval₂ (algebraMap k (B ⧸ J))
          (Ideal.Quotient.mk J (mkB Polynomial.X)) P = Ideal.Quotient.mk J (mkB P) := by
        simp [P, Polynomial.eval₂_sub, Polynomial.eval₂_C, mkB]
        rfl
      change Polynomial.eval₂ (algebraMap k (B ⧸ J)) _ P = 0
      rw [hval, Ideal.Quotient.eq_zero_iff_mem]
      exact Ideal.subset_span rfl)
  obtain ⟨φ, hφ⟩ := Algebra.FormallySmooth.exists_lift J ⟨2, hJ2⟩ π
  obtain ⟨q, hq⟩ := Ideal.Quotient.mk_surjective (φ (AdjoinRoot.root P))
  have hq_mod : P ∣ q - Polynomial.X := by
    have h1 := AlgHom.congr_fun hφ (AdjoinRoot.root P)
    simp only [AlgHom.comp_apply, Ideal.Quotient.mkₐ_eq_mk, π] at h1
    rw [AdjoinRoot.liftAlgHom_root, ← hq, Ideal.Quotient.eq, Ideal.mem_span_singleton] at h1
    obtain ⟨c, hc⟩ := h1
    obtain ⟨r, rfl⟩ := Ideal.Quotient.mk_surjective c
    have h2 : mkB (q - Polynomial.X - P * r) = 0 := by
      rw [map_sub, map_sub, map_mul]
      simp only [mkB] at hc ⊢
      exact sub_eq_zero.mpr hc
    rw [Ideal.Quotient.mkₐ_eq_mk, Ideal.Quotient.eq_zero_iff_mem, Ideal.mem_span_singleton] at h2
    obtain ⟨s, hs⟩ := h2
    exact ⟨r + P * s, by linear_combination hs⟩
  obtain ⟨r, hr⟩ := hq_mod
  have hq_pow : P ^ 2 ∣ q ^ p - Polynomial.C a := by
    have hroot : (AdjoinRoot.root P) ^ p - algebraMap k K a = 0 := by
      have := AdjoinRoot.eval₂_root P
      simp only [P, Polynomial.eval₂_sub, Polynomial.eval₂_pow, Polynomial.eval₂_X,
        Polynomial.eval₂_C] at this
      exact this
    have h2 : mkB (q ^ p - Polynomial.C a) = 0 := by
      have := congrArg φ hroot
      simp only [map_sub, map_pow, AlgHom.commutes, map_zero] at this
      rw [map_sub, map_pow, show mkB q = φ (AdjoinRoot.root P) from hq,
        show mkB (Polynomial.C a) = algebraMap k B a from mkB.commutes a]
      exact this
    rwa [Ideal.Quotient.mkₐ_eq_mk, Ideal.Quotient.eq_zero_iff_mem, Ideal.mem_span_singleton] at h2
  have hqp : q ^ p - Polynomial.C a = P + r ^ p * P ^ p := by
    have hq_eq : q = Polynomial.X + P * r := by linear_combination hr
    rw [hq_eq, add_pow_char, mul_pow]
    ring
  have hP2_dvd_Pp : P ^ 2 ∣ P ^ p := pow_dvd_pow P hp.two_le
  have hP2_dvd_P : P ^ 2 ∣ P := by
    rw [hqp] at hq_pow
    exact (dvd_add_left (dvd_mul_of_dvd_right hP2_dvd_Pp _)).mp hq_pow
  have hdeg : (P ^ 2).natDegree ≤ P.natDegree :=
    Polynomial.natDegree_le_of_dvd hP2_dvd_P (Polynomial.X_pow_sub_C_ne_zero hp.pos a)
  rw [Polynomial.natDegree_pow, Polynomial.natDegree_X_pow_sub_C] at hdeg
  have := hp.two_le; omega

end AlgebraicGeometry
